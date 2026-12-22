/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtCore
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.LpDihWeak
public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesFold

public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesEulerCos
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusBlocks

/-!
# Lp Ext Sound

Kepler.Nli.Tier1Diet.W64b5b.LpExtSound — Soundness of `SimTreeL2Plus` & W4b/W5b DAG Builders.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI (QR NNode idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def qrVal_le qrVal_lt FoldI idxGetG_append
  idxGetG_cons_top fold_cons_eq fold_append_chain boxValidB boxSplitLeft boxSplitRight deltaXY mk2
    mkc mks)
open Kepler.Nli.Engines.LpCompact


/-! ## 0. O(1) `FoldI` Prefix Stepping Helpers -/

private theorem nthOptG_zero {α : Type} (x : α) (xs : List α) : nthOptG (x :: xs) 0 = some x := rfl
private theorem nthOptG_ofNat {α : Type} (x : α) (xs : List α) (n : Nat) (h : n ≠ 0) :
    nthOptG (x :: xs) n = nthOptG xs (n - 1) := by cases n <;> simp_all [nthOptG]

private theorem nthOptG_app_lt {α : Type} : ∀ (m acc : List α) {k : Nat}, k < m.length →
    nthOptG (m ++ acc) k = nthOptG m k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: ms, acc, _ + 1, hk => nthOptG_app_lt ms acc (Nat.lt_of_succ_lt_succ hk)

private theorem idxG_app_lt' {α : Type} {m acc : List α} {base k : Nat} (hb : acc.length = base)
    (hk : k < base) : idxGetG (m ++ acc) k = idxGetG acc k :=
  idxGetG_append m acc k (hb.symm ▸ hk)

private theorem idxG_app_off {α : Type} {m acc : List α} {base j : Nat} (hb : acc.length = base)
    (hj : j < m.length) : idxGetG (m ++ acc) (base + j) = nthOptG m (m.length - 1 - j) := by
  unfold idxGetG
  rw [show (m ++ acc).length = m.length + base by rw [List.length_append, hb],
      show m.length + base - 1 - (base + j) = m.length - 1 - j by omega]
  exact nthOptG_app_lt m acc (by omega)

private theorem idxG_app_base {α : Type} {m acc : List α} {base : Nat} (hb : acc.length = base)
    (hm : 0 < m.length) : idxGetG (m ++ acc) base = nthOptG m (m.length - 1) := by
  simpa using idxG_app_off (j := 0) hb hm

private theorem idxG_app_ge {α : Type} {m acc : List α} {base k : Nat} (hb : acc.length = base)
    (h1 : base ≤ k) (h2 : k < base + m.length) :
    idxGetG (m ++ acc) k = nthOptG m (m.length - 1 - (k - base)) := by
  simpa [show base + (k - base) = k by omega] using idxG_app_off (m := m) hb (j := k - base) (by
    omega)

private theorem idxG_head_app {α : Type} (f : α) (m acc : List α) {k : Nat}
    (hk : k = acc.length + m.length) : idxGetG ((f :: m) ++ acc) k = some f := by
  rw [List.cons_append, show k = (m ++ acc).length by simp [hk]; omega]; exact idxGetG_cons_top f (m
    ++ acc)

private theorem foldI_cons_app {α : Type} {n : Nat} {step : List α → NNode n → Option α}
    {nd : NNode n} {ns : List (NNode n)} {m acc : List α} :
    FoldI step (nd :: ns) (m ++ acc) =
      match step (m ++ acc) nd with | some v => FoldI step ns ((v :: m) ++ acc) | none => none :=
        rfl

private theorem foldI_nil_app {α : Type} {n : Nat} {step : List α → NNode n → Option α}
    {m acc : List α} : FoldI step [] (m ++ acc) = some (m ++ acc) := rfl

private theorem fold_step_add' {a b : Nat} {ns : List (NNode 6)} {m acc res : List ((Fin 6 → ℝ) →
  ℝ)}
    {A B : (Fin 6 → ℝ) → ℝ}
    (hA : idxGetG (m ++ acc) a = some A) (hB : idxGetG (m ++ acc) b = some B)
    (hrest : FoldI evalLpFunI ns (((fun x => A x + B x) :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mk2 2 a b :: ns) (m ++ acc) = some res := by
  rw [foldI_cons_app]; simp only [evalLpFunI, evalLpFun, mk2, hA, hB]; exact hrest

private theorem fold_step_sub' {a b : Nat} {ns : List (NNode 6)} {m acc res : List ((Fin 6 → ℝ) →
  ℝ)}
    {A B : (Fin 6 → ℝ) → ℝ}
    (hA : idxGetG (m ++ acc) a = some A) (hB : idxGetG (m ++ acc) b = some B)
    (hrest : FoldI evalLpFunI ns (((fun x => A x - B x) :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mk2 3 a b :: ns) (m ++ acc) = some res := by
  rw [foldI_cons_app]; simp only [evalLpFunI, evalLpFun, mk2, hA, hB]; exact hrest

private theorem fold_step_mul' {a b : Nat} {ns : List (NNode 6)} {m acc res : List ((Fin 6 → ℝ) →
  ℝ)}
    {A B : (Fin 6 → ℝ) → ℝ}
    (hA : idxGetG (m ++ acc) a = some A) (hB : idxGetG (m ++ acc) b = some B)
    (hrest : FoldI evalLpFunI ns (((fun x => A x * B x) :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mk2 4 a b :: ns) (m ++ acc) = some res := by
  rw [foldI_cons_app]; simp only [evalLpFunI, evalLpFun, mk2, hA, hB]; exact hrest

private theorem fold_step_sqrt' {a : Nat} {p0 p1 p2 p3 : QR} {ns : List (NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {A : (Fin 6 → ℝ) → ℝ}
    (hA : idxGetG (m ++ acc) a = some A)
    (hrest : FoldI evalLpFunI ns (((fun x => Real.sqrt (A x)) :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mks a p0 p1 p2 p3 :: ns) (m ++ acc) = some res := by
  rw [foldI_cons_app]; simp only [evalLpFunI, evalLpFun, mks, hA]; exact hrest

private theorem fold_step_c' {q : QR} {c : ℝ} {ns : List (NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)}
    (hc : (qrToQ q : ℝ) = c)
    (hrest : FoldI evalLpFunI ns (((fun _ => c) :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mkc q :: ns) (m ++ acc) = some res := by
  rw [foldI_cons_app]; simp only [evalLpFunI, evalLpFun, mkc, hc]; exact hrest

private theorem inv_hy0 {acc} (h : LpPreludeInv acc) : idxGetG acc 0 = some (fun x => x 0) := h.hy 0
private theorem inv_hy1 {acc} (h : LpPreludeInv acc) : idxGetG acc 1 = some (fun x => x 1) := h.hy 1
private theorem inv_hy2 {acc} (h : LpPreludeInv acc) : idxGetG acc 2 = some (fun x => x 2) := h.hy 2
private theorem inv_hx0 {acc} (h : LpPreludeInv acc) : idxGetG acc 6 = some (fun x => x 0 * x 0) :=
  h.hx 0
private theorem inv_hx1 {acc} (h : LpPreludeInv acc) : idxGetG acc 7 = some (fun x => x 1 * x 1) :=
  h.hx 1
private theorem inv_hx2 {acc} (h : LpPreludeInv acc) : idxGetG acc 8 = some (fun x => x 2 * x 2) :=
  h.hx 2
private theorem inv_hx4 {acc} (h : LpPreludeInv acc) : idxGetG acc 10 = some (fun x => x 4 * x 4) :=
  h.hx 4
private theorem inv_hx5 {acc} (h : LpPreludeInv acc) : idxGetG acc 11 = some (fun x => x 5 * x 5) :=
  h.hx 5

/-! ## 1. `SimTreeL2Plus` Master Soundness (with `simMonoPin` & `simTreeTagOk`) -/

/-- Check the allowed evaluator tags throughout the simultaneous certificate tree. -/
def simTreeTagOk (tagOk : Nat → Nat → Bool) : SimTreeL2Plus → Bool
  | .k2t t _ | .quad t _ | .dualChol t _ _ => tagOk 0 t
  | .disj d (.k2t t _) | .disj d (.quad t _) | .disj d (.dualChol t _ _) => tagOk d t
  | .disj _ _ => false
  | .bisect _ _ l r => simTreeTagOk tagOk l && simTreeTagOk tagOk r
  | .monoPin _ _ t _ ch => tagOk 0 t && simTreeTagOk tagOk ch
  | .simMonoPin _ _ ts _ ch =>
      (let rec
        /-- Check all certificate tags in order, starting from the current formula index. -/
        go : Nat → List Nat → Bool
        | _, [] => true
        | i, t :: rest => tagOk i t && go (i + 1) rest
       go 0 ts) && simTreeTagOk tagOk ch
  | .concaveSplit _ t _ lo hi => tagOk 0 t && simTreeTagOk tagOk lo && simTreeTagOk tagOk hi
  | .symPrune _ _ | .guardPrune => true

private theorem simTagGo_get (tagOk : Nat → Nat → Bool) :
    ∀ (k : Nat) (ts : List Nat), simTreeTagOk.go tagOk k ts = true →
      ∀ (j t : Nat), ts[j]? = some t → tagOk (k + j) t = true
  | _, [], _, _, _, h => by simp at h
  | _, _ :: _, hok, 0, _, h => by simp_all [simTreeTagOk.go]
  | k, _ :: rest, hok, j + 1, t, h => by
      simp only [simTreeTagOk.go, Bool.and_eq_true] at hok; simp only [List.getElem?_cons_succ] at h
      simpa [show k + 1 + j = k + (j + 1) by omega] using simTagGo_get tagOk (k + 1) rest hok.2 j t
        h

/-! ## 1. Wave W4b DAG Vocabulary & Fold Soundness -/

theorem vocab_eulerTaumPureBlock (sig : Nat) (s0 s1 s2 s3 : QR) :
    ∀ nd ∈ (eulerTaumPureBlock sig s0 s1 s2 s3).1, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold eulerTaumPureBlock; dsimp only
  refine vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list
    vocab_lpPrelude (vocab_lpDelta _ _ _ _ _)) ?_) (vocab_lpDih _ _ _)) (vocab_lpDih _ _ _))
      (vocab_lpDih _ _ _)) ?_ <;> simp [mk2]

theorem vocab_mud222Block (ia ib ic : Nat) (m0 m1 m2 m3 : QR) (base : Nat) :
    ∀ nd ∈ mud222Block ia ib ic m0 m1 m2 m3 base, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mud222Block; refine vocab_list (vocab_list ?_ (vocab_deltaFromABlock _ _ _ _ _ _ _)) ?_ <;>
    simp [mk2, mkc, mks]

theorem vocab_flatTerm2Block (dVal : QR) (ia ib ic : Nat) (f0 f1 f2 f3 e0 e1 e2 e3 : QR) (base :
  Nat) :
    ∀ nd ∈ flatTerm2Block dVal ia ib ic f0 f1 f2 f3 e0 e1 e2 e3 base, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold flatTerm2Block; refine vocab_list (vocab_ups _ _ _ _) ?_; simp [mk2, mkc, mks]

theorem vocab_mkDeltaGtNodes (sVal thresh : QR) (ia ib ic tags : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkDeltaGtNodes sVal thresh ia ib ic tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkDeltaGtNodes
  refine vocab_list (vocab_list (vocab_list vocab_lpPrelude ?_) (vocab_deltaFromABlock _ _ _ _ _ _
    _)) ?_ <;> simp [mk2, mkc]

theorem vocab_mkW4b2320Nodes (c0 : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b2320Nodes c0 sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b2320Nodes; split
  · refine vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _) (vocab_mud222Block _ _ _ _ _
    _ _ _)) ?_; simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkW4b7903Nodes (c0 : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b7903Nodes c0 sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b7903Nodes; split
  · refine vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _) (vocab_mud222Block _ _ _ _ _
    _ _ _)) ?_; simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkW4b7997Nodes (c0 : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b7997Nodes c0 sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b7997Nodes; split
  · refine vocab_list (vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _)
      (vocab_mud222Block _ _ _ _ _ _ _ _)) (vocab_mud222Block _ _ _ _ _ _ _ _)) ?_; simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkW4b2565Nodes (c0 : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b2565Nodes c0 sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b2565Nodes; split
  · refine vocab_list (vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _)
      (vocab_flatTerm2Block _ _ _ _ _ _ _ _ _ _ _ _ _)) (vocab_mud222Block _ _ _ _ _ _ _ _)) ?_;
        simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkW4b1008Nodes (cLin : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b1008Nodes cLin sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b1008Nodes; split
  · refine vocab_list (vocab_list (vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _)
      (vocab_flatTerm2Block _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_) (vocab_flatTerm2Block _ _ _ _ _ _ _ _ _
        _ _ _ _)) ?_ <;> simp [mk2, mkc]
  · intro _ h; cases h

theorem fold_eulerTaumPureBlock {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdelta : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (s0 s1 s2 s3 : QR) :
    ∃ (ft : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (eulerTaumPureBlock sig s0 s1 s2 s3).1 [] = some (ft :: rest) ∧
      (ft :: rest).length = (eulerTaumPureBlock sig s0 s1 s2 s3).2 + 1 ∧
      LpPreludeInv (ft :: rest) ∧
      (∀ x, (tBox root).mem x → ft x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  have hy0 := inv_hy0 hinv0.toLpPreludeInv; have hy1 := inv_hy1 hinv0.toLpPreludeInv; have hy2 :=
    inv_hy2 hinv0.toLpPreludeInv
  have hsol : ∃ f63 mSol,
      FoldI evalLpFunI [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2
        4 2 33,
        mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] ([] ++ acc0) =
        some ((f63 :: mSol) ++ acc0) ∧ mSol.length = 12 ∧
      (∀ x, f63 x = Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4)
        (x 5))⁻¹) * 2) := by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt' hlen0, idxG_app_ge
          hlen0,
       nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
         Nat.reduceAdd, Nat.reduceSub,
       hy0, hy1, hy2, hinv0.hc2, hinv0.ha1, hinv0.ha2, hinv0.ha3, hinv0.hsqrtD]
    exact ⟨_, _, rfl, rfl, fun _ => by unfold twoEulerAY; ring_nf⟩
  obtain ⟨f63, mSol, hfoldSol, hmSol, hf63⟩ := hsol; simp only [List.nil_append] at hfoldSol
  set accS := (f63 :: mSol) ++ acc0; have hinvS : LpDeltaInv accS := hinv0.append (f63 :: mSol)
  have hlenS : accS.length = 64 := by simp [accS, hmSol, hlen0]
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64; set b1 := b0 + (lpDihBlock 0 t0 b0).length
  set b2 := b1 + (lpDihBlock 1 t1 b1).length; set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_pt 0 (by omega) t0 accS hinvS
  rw [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS; have hlenD0 : accD0.length = b1 := by
    simp only [accD0, List.length_append, hld0, hlenS, b1, b0]
    omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_pt 1 (by omega) t1 accD0 (hinvS.append
    _); rw [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0; have hlenD1 : accD1.length = b2 := by
    simp only [accD1, List.length_append, hld1, hlenD0, b2]
    omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_pt 2 (by omega) t2 accD1 ((hinvS.append
    _).append _); rw [hlenD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1; have hinvD2 : LpDeltaInv accD2 := ((hinvS.append _).append
    _).append _
  have hlenD2 : accD2.length = b := by simp only [accD2, List.length_append, hld2, hlenD1, b]; omega
  have hld0' : 1 ≤ (lpDihBlock 0 t0 b0).length := by simp only [List.length_cons] at hld0; omega
  have hld1' : 1 ≤ (lpDihBlock 1 t1 b1).length := by simp only [List.length_cons] at hld1; omega
  have hld2' : 1 ≤ (lpDihBlock 2 t2 b2).length := by simp only [List.length_cons] at hld2; omega
  have hget_63 : idxGetG accD2 63 = some f63 := by
    rw [idxGetG_append _ accD1 63 (by omega), idxGetG_append _ accD0 63 (by omega), idxGetG_append _
      accS 63 (by omega)]
    exact idxG_head_app f63 mSol acc0 (by omega)
  have hget_d0 : idxGetG accD2 (b0 + (lpDihBlock 0 t0 b0).length - 1) = some fd0 := by
    rw [idxGetG_append _ accD1 _ (by omega), idxGetG_append _ accD0 _ (by omega)]
    exact idxG_head_app fd0 md0 accS (by simp only [List.length_cons] at hld0; omega)
  have hget_d1 : idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 := by
    rw [idxGetG_append _ accD1 _ (by omega)]
    exact idxG_head_app fd1 md1 accD0 (by
      simp only [List.length_cons] at hld1
      omega)
  have hget_d2 : idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 :=
    idxG_head_app fd2 md2 accD1 (by simp only [List.length_cons] at hld2; omega)
  have hyD0 := inv_hy0 hinvD2.toLpPreludeInv; have hyD1 := inv_hy1 hinvD2.toLpPreludeInv; have hyD2
    := inv_hy2 hinvD2.toLpPreludeInv
  have hb_ge : b0 + (lpDihBlock 0 t0 b0).length - 1 < b ∧ b1 + (lpDihBlock 1 t1 b1).length - 1 < b ∧
      b2 + (lpDihBlock 2 t2 b2).length - 1 < b ∧ 64 ≤ b := by dsimp only [b, b2, b1, b0]; omega
  have htail : ∃ u12 mT,
      FoldI evalLpFunI [mk2 3 0 14, mk2 4 b 22, mk2 3 1 14, mk2 4 (b+2) 22, mk2 3 2 14, mk2 4 (b+4)
        22,
        mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+1), mk2 4 (b1 + (lpDihBlock 1 t1 b1).length
          - 1) (b+3),
        mk2 2 (b+6) (b+7), mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+5),
        mk2 2 (b+8) (b+9), mk2 2 63 (b+10), mk2 3 (b+11) 20] ([] ++ accD2) = some ((u12 :: mT) ++
          accD2) ∧ mT.length = 12 ∧
      (∀ x, u12 x = f63 x + (fd0 x * ((x 0 - 2) * ((25 / 13 : ℝ) * const1)) +
        fd1 x * ((x 1 - 2) * ((25 / 13 : ℝ) * const1)) + fd2 x * ((x 2 - 2) * ((25 / 13 : ℝ) *
          const1))) - sol0) := by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2,
       idxG_app_lt' hlenD2, idxG_app_off hlenD2, idxG_app_base hlenD2, nthOptG_zero, nthOptG_ofNat,
       List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
       hyD0, hyD1, hyD2, hinvD2.hc2, hinvD2.hRhoSlope, hinvD2.hSol0, hget_d0, hget_d1, hget_d2,
         hget_63]
    exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
  obtain ⟨u12, mT, hfoldT, hmT, hu12⟩ := htail; simp only [List.nil_append] at hfoldT
  refine ⟨u12, mT ++ accD2, ?_, by
    simp [eulerTaumPureBlock, hmT, hlenD2, b, b2, b1, b0, t0, t1, t2]
    omega,
    (hinvD2.append (u12 :: mT)).toLpPreludeInv, fun x hx => ?_⟩
  · have h := fold_append_chain hfold0 (fold_append_chain hfoldSol (fold_append_chain hfd0
    (fold_append_chain hfd1 (fold_append_chain hfd2 hfoldT))))
    dsimp only [t0, t1, t2, b0, b1, b2, b] at h; unfold eulerTaumPureBlock; dsimp only; simpa only
      [List.append_assoc, List.cons_append] using h
  · have hd0 := hfd0_eq x (hcoord x hx) (hdelta x hx) (fun _ => hlo0 x hx) (fun _ _ => by omega)
    have hd1 := hfd1_eq x (hcoord x hx) (hdelta x hx) (fun _ => by omega) (fun _ _ => by omega)
    have hd2 := hfd2_eq x (hcoord x hx) (hdelta x hx) (fun _ => by omega) (fun _ _ => by omega)
    have htc := taumCombo_eq_eulerTaum 0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hcoord x hx 0) (hcoord x hx 1) (hcoord x hx 2) (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx)
        (hdelta x hx)
    have hdxy : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
    simp only [hu12 x, hf63 x, hd0, hd1, hd2, cycDihY, hdxy]; change _ = taum (x 0) (x 1) (x 2) (x
      3) (x 4) (x 5); linarith

theorem fold_mud222Block (ia ib ic : Fin 6) (m0 m1 m2 m3 : QR)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ (fm : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (mud222Block ia.val ib.val ic.val m0 m1 m2 m3 acc.length) acc = some (fm ::
        more ++ acc) ∧
      more.length = 23 ∧
      (∀ x, fm x = (247 / 2500 - (1 / 100 : ℝ) * (x ia + x ib)) *
        Real.sqrt (deltaX 4 (x ia * x ia) (x ib * x ib) (x ic * x ic) 4 4)) := by
  set base := acc.length; have h24 : 24 ≤ base := hinv.hlen; have hbEq : acc.length = base := rfl
  have hxa := hinv.hx ia; have hxb := hinv.hx ib; have hxc := hinv.hx ic
  have hfA1 : ∃ a1 a0, FoldI evalLpFunI [mk2 2 (6 + ia.val) (6 + ib.val), mk2 3 base (6 + ic.val)]
    ([] ++ acc) =
      some ([a1, a0] ++ acc) ∧ (∀ x, a1 x = x ia * x ia + x ib * x ib - x ic * x ic) := by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt' hbEq, idxG_app_base
          hbEq,
       nthOptG_zero, List.length_cons, List.length_nil, Nat.sub_self, hxa, hxb, hxc]
    exact ⟨_, _, rfl, fun _ => rfl⟩
  obtain ⟨a1, a0, hA1, ha1⟩ := hfA1; simp only [List.nil_append] at hA1
  set acc1 := [a1, a0] ++ acc; have hlen1 : acc1.length = base + 2 := by simp [acc1, base]
  have hinv1 : LpPreludeInv acc1 := hinv.append [a1, a0]
  obtain ⟨fDx, mDx, hfDx, hlDx, hfDx_eq⟩ := fold_deltaFromABlock 16 (6 + ia.val) (6 + ib.val)
    (base + 1) (6 + ib.val) (6 + ia.val) acc1 _ _ _ a1 _ _
    hinv1 hinv1.hc4 (by omega) (hinv1.hx ia) (by omega) (hinv1.hx ib) (by omega)
    (idxG_head_app a1 [a0] acc (by simp [base])) (by omega) (hinv1.hx ib) (by omega) (hinv1.hx ia)
      (by omega)
  rw [hlen1] at hfDx
  set acc2 := (fDx :: mDx) ++ acc1
  have hlen2 : acc2.length = base + 17 := by
    simp [acc2, hlDx,
    hlen1]
    omega
  have hinv2 : LpPreludeInv acc2 := hinv1.append (fDx :: mDx)
  have hgetDx : idxGetG acc2 (base + 16) = some fDx := idxG_head_app fDx mDx acc1 (by rw [hlen1,
    hlDx])
  have hya2 := hinv2.hy ia; have hyb2 := hinv2.hy ib
  have hfT : ∃ t6 mT, FoldI evalLpFunI [mkc ⟨247, 2499⟩, mkc ⟨1, 99⟩, mk2 2 ia.val ib.val,
      mk2 4 (base+18) (base+19), mk2 3 (base+17) (base+20), mks (base+16) m0 m1 m2 m3, mk2 4
        (base+21) (base+22)] ([] ++ acc2) =
      some ((t6 :: mT) ++ acc2) ∧ mT.length = 6 ∧
      (∀ x, t6 x = ((qrToQ ⟨247, 2499⟩ : ℝ) - (qrToQ ⟨1, 99⟩ : ℝ) * (x ia + x ib)) * Real.sqrt (fDx
        x)) := by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, mks,
       idxG_app_lt' hlen2, idxG_app_off hlen2, idxG_app_base hlen2, nthOptG_zero, nthOptG_ofNat,
       List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
       hya2, hyb2, hgetDx, show base + 18 = base + 17 + 1 by omega, show base + 19 = base + 17 + 2
         by omega,
       show base + 20 = base + 17 + 3 by omega, show base + 21 = base + 17 + 4 by omega, show base +
         22 = base + 17 + 5 by omega]
    exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
  obtain ⟨t6, mT, hT, hmT, ht6⟩ := hfT; simp only [List.nil_append] at hT
  refine ⟨t6, mT ++ (fDx :: mDx) ++ [a1, a0],
    by unfold mud222Block; simpa only [acc2, acc1, List.append_assoc, List.cons_append] using
      fold_append_chain hA1 (fold_append_chain hfDx hT),
    by simp [hmT, hlDx], fun x => ?_⟩
  rw [ht6 x, hfDx_eq x, ha1 x]; simp only [qrToQ_eq_real]
  rw [show 4 * 4 * (x ia * x ia * (x ib * x ib)) - 4 * ((x ia * x ia + x ib * x ib - x ic * x ic) *
      (x ia * x ia + x ib * x ib - x ic * x ic)) - x ia * x ia * (x ib * x ib * (x ib * x ib)) -
      x ib * x ib * (x ia * x ia * (x ia * x ia)) + (x ia * x ia + x ib * x ib - x ic * x ic) * (x
        ib * x ib) * (x ia * x ia) =
      deltaX 4 (x ia * x ia) (x ib * x ib) (x ic * x ic) 4 4 by unfold deltaX; ring]; norm_num

theorem fold_flatTerm2Block (dVal : QR) (ia ib ic : Fin 6) (f0 f1 f2 f3 e0 e1 e2 e3 : QR)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ (ff : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (flatTerm2Block dVal ia.val ib.val ic.val f0 f1 f2 f3 e0 e1 e2 e3 acc.length)
        acc =
        some (ff :: more ++ acc) ∧ more.length = 27 ∧
      (∀ x, ff x = sol0 * (25 / 13 : ℝ) *
        (Real.sqrt (((x ia * x ia + x ib * x ib - x ic * x ic + 8) * (1 / 2)) +
          Real.sqrt ((16 - x ic * x ic) * upsX (x ia * x ia) (x ib * x ib) (x ic * x ic) -
            4 * (qrToQ dVal : ℝ)) * (2 * x ic)⁻¹) - 63 / 25)) := by
  set base := acc.length; have h24 : 24 ≤ base := hinv.hlen
  obtain ⟨mU, hfU, hlU⟩ := fold_upsBlock ia ib ic acc hinv
  set fUps : (Fin 6 → ℝ) → ℝ := fun x => upsX (x ia * x ia) (x ib * x ib) (x ic * x ic)
  set acc1 := (fUps :: mU) ++ acc
  have hlen1 : acc1.length = base + 6 := by
    simp [acc1, hlU, base]
    omega
  have hinv1 : LpPreludeInv acc1 := hinv.append (fUps :: mU)
  have hgetU : idxGetG acc1 (base + 5) = some fUps := idxG_head_app fUps mU acc (by rw [hlU])
  have hxa := hinv1.hx ia; have hxb := hinv1.hx ib; have hxc := hinv1.hx ic; have hyc := hinv1.hy ic
  have hR : ∃ c21 mR, FoldI evalLpFunI
      [mkc ⟨16, 0⟩, mk2 3 (base+6) (6+ic.val), mk2 4 (base+7) (base+5), mkc (dVal.mul ⟨4, 0⟩),
       mk2 3 (base+8) (base+9), mk2 2 (6+ia.val) (6+ib.val), mk2 3 (base+11) (6+ic.val), mkc ⟨8, 0⟩,
       mk2 2 (base+12) (base+13), mkc ⟨1, 1⟩, mk2 4 (base+14) (base+15), mks (base+10) f0 f1 f2 f3,
       mk2 4 14 ic.val, mk2 5 (base+18) 0, mk2 4 (base+17) (base+19), mk2 2 (base+16) (base+20),
       mkc ⟨25, 12⟩, mk2 4 20 (base+22), mks (base+21) e0 e1 e2 e3, mkc ⟨63, 24⟩,
       mk2 3 (base+24) (base+25), mk2 4 (base+23) (base+26)] ([] ++ acc1) = some ((c21 :: mR) ++
         acc1) ∧
      mR.length = 21 ∧
      (∀ x, c21 x = sol0 * (qrToQ ⟨25, 12⟩ : ℝ) *
        (Real.sqrt (((x ia * x ia + x ib * x ib - x ic * x ic + (qrToQ ⟨8, 0⟩ : ℝ)) * (qrToQ ⟨1, 1⟩
          : ℝ)) +
          Real.sqrt (((qrToQ ⟨16, 0⟩ : ℝ) - x ic * x ic) * fUps x - (qrToQ (dVal.mul ⟨4, 0⟩) : ℝ)) *
          (2 * x ic)⁻¹) - (qrToQ ⟨63, 24⟩ : ℝ))) := by
    have hge : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat), 6 ≤ j → j < 6 + m.length →
        idxGetG (m ++ acc1) (base + j) = nthOptG m (m.length - 1 - (j - 6)) := fun m j h1 h2 => by
      simpa [show base + 6 + (j - 6) = base + j by omega] using idxG_app_off (m := m) hlen1 (j := j
        - 6) (by omega)
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, mks,
       idxG_app_lt' hlen1, hge, nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil,
       Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub, hxa, hxb, hxc, hyc, hgetU,
         hinv1.hc2, hinv1.hSol0]
    exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
  obtain ⟨c21, mR, hfR, hmR, hc21⟩ := hR; simp only [List.nil_append] at hfR
  refine ⟨c21, mR ++ (fUps :: mU),
    by unfold flatTerm2Block; simpa only [acc1, base, List.append_assoc, List.cons_append] using
      fold_append_chain hfU hfR,
    by simp [hmR, hlU], fun x => ?_⟩
  rw [hc21 x, show (qrToQ (dVal.mul ⟨4, 0⟩) : ℝ) = 4 * (qrToQ dVal : ℝ) by
    have hd1 : (dVal.d + 1) * (0 + 1) - 1 = dVal.d := by omega
    simp only [OxI.QR.mul, qrToQ_eq_real, hd1]; push_cast; ring]
  simp only [qrToQ_eq_real, fUps]; norm_num

private theorem fold_deltaHead7 (sVal : QR) (ia ib ic : Fin 6) :
    ∃ (fDx : (Fin 6 → ℝ) → ℝ) (acc2 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpPreludeNodes ++
        [mkc sVal, mk2 2 (6+ia.val) (6+ib.val), mk2 3 25 (6+ic.val),
         mk2 2 24 (6+ib.val), mk2 3 27 16, mk2 2 24 (6+ia.val), mk2 3 29 16] ++
        deltaFromABlock 24 (6+ia.val) (6+ib.val) 26 28 30 31) [] = some (fDx :: acc2) ∧
      (fDx :: acc2).length = 46 ∧
      (∀ x, fDx x = deltaX (qrToQ sVal : ℝ) (x ia * x ia) (x ib * x ib) (x ic * x ic) 4 4) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
  have hxa := hinv0.hx ia; have hxb := hinv0.hx ib; have hxc := hinv0.hx ic
  have hH : ∃ mH : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI [mkc sVal, mk2 2 (6+ia.val) (6+ib.val), mk2 3 25 (6+ic.val),
        mk2 2 24 (6+ib.val), mk2 3 27 16, mk2 2 24 (6+ia.val), mk2 3 29 16] ([] ++ acc0) = some (mH
          ++ acc0) ∧ mH.length = 7 ∧
      idxGetG (mH ++ acc0) 24 = some (fun _ => (qrToQ sVal : ℝ)) ∧
      idxGetG (mH ++ acc0) 26 = some (fun x => x ia * x ia + x ib * x ib - x ic * x ic) ∧
      idxGetG (mH ++ acc0) 28 = some (fun x => (qrToQ sVal : ℝ) + x ib * x ib - 4) ∧
      idxGetG (mH ++ acc0) 30 = some (fun x => (qrToQ sVal : ℝ) + x ia * x ia - 4) := by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, idxG_app_lt' hlen0,
          idxG_app_ge hlen0,
       nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
         Nat.reduceAdd, Nat.reduceSub,
       hxa, hxb, hxc, hinv0.hc4]
    refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [idxG_app_ge hlen0 (by omega) (by simp)]; rfl
    · rw [idxG_app_ge hlen0 (by omega) (by simp)]; rfl
    · rw [idxG_app_ge hlen0 (by omega) (by simp)]; rfl
    · rw [idxG_app_ge hlen0 (by omega) (by simp)]; rfl
  obtain ⟨mH, hfH, hmH, hg24, hg26, hg28, hg30⟩ := hH; simp only [List.nil_append] at hfH
  set acc1 := mH ++ acc0; have hlen1 : acc1.length = 31 := by simp [acc1, hmH, hlen0]
  have hinv1 : LpPreludeInv acc1 := hinv0.append mH
  obtain ⟨fDx, mDx, hfDx, hlDx, hfDx_eq⟩ := fold_deltaFromABlock 24 (6+ia.val) (6+ib.val) 26 28 30
    acc1
    _ _ _ _ _ _ hinv1 hg24 (by omega) (hinv1.hx ia) (by omega) (hinv1.hx ib) (by omega) hg26 (by
      omega) hg28 (by omega) hg30 (by omega)
  rw [hlen1] at hfDx
  exact ⟨fDx, mDx ++ acc1, fold_append_chain (fold_append_chain hfold0 hfH) hfDx,
    by simp [hlDx, hlen1], fun x => by rw [hfDx_eq x]; unfold deltaX; ring⟩

theorem fold_mkDeltaGtNodes (sVal thresh : QR) (ia ib ic : Fin 6) (tags : Nat) (sqrts : List QR) :
    ∃ ff fs, FoldI evalLpFunI (mkDeltaGtNodes sVal thresh ia.val ib.val ic.val tags sqrts) [] = some
      (ff :: fs) ∧
      (∀ x, ff x = deltaX (qrToQ sVal : ℝ) (x ia * x ia) (x ib * x ib) (x ic * x ic) 4 4 - (qrToQ
        thresh : ℝ)) := by
  obtain ⟨fDx, acc2, hpre, hlen2, hdx⟩ := fold_deltaHead7 sVal ia ib ic
  have hg45 : idxGetG (fDx :: acc2) 45 = some fDx := idxG_head_app fDx [] acc2 (by
    simp at hlen2
    simp
    omega)
  have hfT : FoldI evalLpFunI [mkc thresh, mk2 3 45 46] ([] ++ (fDx :: acc2)) =
      some ([fun x => fDx x - (qrToQ thresh : ℝ), fun _ => (qrToQ thresh : ℝ)] ++ (fDx :: acc2)) :=
        by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, idxG_app_lt' hlen2,
          idxG_app_ge hlen2,
       nthOptG_zero, List.length_cons, List.length_nil, Nat.sub_self, hg45]
  simp only [List.nil_append] at hfT
  exact ⟨_, _, by unfold mkDeltaGtNodes; simpa only [List.append_assoc, List.cons_append] using
    fold_append_chain hpre hfT, fun x => by rw [hdx x]⟩

/-- Real value of the μ expression used in the 2.22 score bound. -/
noncomputable def mud222Val (ia ib ic : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  (247 / 2500 - (1 / 100 : ℝ) * (x ia + x ib)) * Real.sqrt (deltaX 4 (x ia * x ia) (x ib * x ib) (x
    ic * x ic) 4 4)

/-- Real value of the second flat-edge correction term. -/
noncomputable def flatTerm2Val (dVal : ℝ) (ia ib ic : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  sol0 * (25 / 13 : ℝ) *
    (Real.sqrt (((x ia * x ia + x ib * x ib - x ic * x ic + 8) * (1 / 2)) +
      Real.sqrt ((16 - x ic * x ic) * upsX (x ia * x ia) (x ib * x ib) (x ic * x ic) - 4 * dVal) *
        (2 * x ic)⁻¹) - 63 / 25)

private theorem fold_w4b_single_mud {root : CBox6} (ia ib ic : Fin 6)
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) (hdelta : ∀ x, (tBox root).mem x → 0 <
      deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0) (s0 s1 s2 s3
      m0 m1 m2 m3 : QR) :
    let (et, tmIdx) := eulerTaumPureBlock sig s0 s1 s2 s3; let b1 := tmIdx + 1; let b2 := b1 + 24
    ∃ ff fs, FoldI evalLpFunI (et ++ mud222Block ia.val ib.val ic.val m0 m1 m2 m3 b1 ++
      [mk2 2 tmIdx (b1 + 23), mk2 3 b2 20, mkc c0, mk2 2 (b2 + 1) (b2 + 2)]) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + mud222Val ia ib ic
        x - sol0 + (qrToQ c0 : ℝ)) := by
  dsimp only
  obtain ⟨ft, rt, hft, hlt, hinvt, hft_eq⟩ := fold_eulerTaumPureBlock hcoord hdelta hlo0 hu1 hu2 hu3
    hea sig htag s0 s1 s2 s3
  set accT := ft :: rt; set tmIdx := (eulerTaumPureBlock sig s0 s1 s2 s3).2; have h24 : 24 ≤ tmIdx +
    1 := hlt ▸ hinvt.hlen
  obtain ⟨fm, mm, hfm, hlm, hfm_eq⟩ := fold_mud222Block ia ib ic m0 m1 m2 m3 accT hinvt
  rw [hlt] at hfm
  set accM := (fm :: mm) ++ accT
  have hlenM : accM.length = tmIdx + 1 + 24 := by
    simp [accM, hlm,
    hlt]
    omega
  have hinvM : LpPreludeInv accM := hinvt.append (fm :: mm)
  have hgetT2 : idxGetG accM tmIdx = some ft := by
    rw [idxGetG_append _ accT tmIdx (by omega)]
    exact idxG_head_app ft [] rt (by
      simp only [accT, List.length_cons] at hlt
      simp
      omega)
  have hgetM : idxGetG accM (tmIdx + 1 + 23) = some fm := idxG_head_app fm mm accT (by rw [hlt,
    hlm])
  have hfZ : ∃ z3 mZ, FoldI evalLpFunI [mk2 2 tmIdx (tmIdx + 1 + 23), mk2 3 (tmIdx + 1 + 24) 20, mkc
    c0,
      mk2 2 (tmIdx + 1 + 24 + 1) (tmIdx + 1 + 24 + 2)] ([] ++ accM) = some ((z3 :: mZ) ++ accM) ∧
      (∀ x, z3 x = ft x + fm x - sol0 + (qrToQ c0 : ℝ)) := by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, idxG_app_lt' hlenM,
          idxG_app_off hlenM, idxG_app_base hlenM,
       nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
         Nat.reduceAdd, Nat.reduceSub,
       hgetT2, hgetM, hinvM.hSol0]
    exact ⟨_, _, rfl, fun _ => rfl⟩
  obtain ⟨z3, mZ, hZ, hz3⟩ := hfZ; simp only [List.nil_append] at hZ
  refine ⟨z3, mZ ++ accM, fold_append_chain (fold_append_chain hft hfm) hZ, fun x hx => ?_⟩
  rw [hz3 x, hft_eq x hx, hfm_eq x]
  rfl

theorem fold_mkW4b2320Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) (hdelta : ∀ x, (tBox root).mem x → 0 <
      deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b2320Nodes c0 sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b2320Nodes c0 sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + mud222Val 0 2 4 x
        - sol0 + (qrToQ c0 : ℝ)) := by
  revert hne; unfold mkW4b2320Nodes; split
  · intro _
    exact fold_w4b_single_mud 0 2 4 hcoord hdelta hlo0 hu1 hu2 hu3 hea c0 sig htag _ _ _ _ _ _ _ _
  · intro h; exact absurd rfl h

theorem fold_mkW4b7903Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) (hdelta : ∀ x, (tBox root).mem x → 0 <
      deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b7903Nodes c0 sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b7903Nodes c0 sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + mud222Val 0 1 5 x
        - sol0 + (qrToQ c0 : ℝ)) := by
  revert hne; unfold mkW4b7903Nodes; split
  · intro _
    exact fold_w4b_single_mud 0 1 5 hcoord hdelta hlo0 hu1 hu2 hu3 hea c0 sig htag _ _ _ _ _ _ _ _
  · intro h; exact absurd rfl h

theorem fold_mkW4b7997Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) (hdelta : ∀ x, (tBox root).mem x → 0 <
      deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b7997Nodes c0 sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b7997Nodes c0 sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
        (mud222Val 0 1 5 x + mud222Val 0 2 4 x) - 2 * sol0 + (qrToQ c0 : ℝ)) := by
  revert hne; unfold mkW4b7997Nodes; split
  · rename_i s0 s1 s2 s3 a0 a1 a2 a3 b0 b1 b2 b3; intro _; dsimp only
    obtain ⟨ft, rt, hft, hlt, hinvt, hft_eq⟩ := fold_eulerTaumPureBlock hcoord hdelta hlo0 hu1 hu2
      hu3 hea sig htag s0 s1 s2 s3
    set accT := ft :: rt; set tmIdx := (eulerTaumPureBlock sig s0 s1 s2 s3).2; have h24 : 24 ≤ tmIdx
      + 1 := hlt ▸ hinvt.hlen
    obtain ⟨fm1, mm1, hfm1, hlm1, hfm1_eq⟩ := fold_mud222Block 0 1 5 a0 a1 a2 a3 accT hinvt
    rw [hlt] at hfm1
    set acc1 := (fm1 :: mm1) ++ accT
    have hlen1 : acc1.length = tmIdx + 1 + 24 := by
      simp [acc1,
      hlm1, hlt]
      omega
    obtain ⟨fm2, mm2, hfm2, hlm2, hfm2_eq⟩ := fold_mud222Block 0 2 4 b0 b1 b2 b3 acc1 (hinvt.append
      _); rw [hlen1] at hfm2
    set acc2 := (fm2 :: mm2) ++ acc1; set p3 := tmIdx + 1 + 24 + 24; have hlen2 : acc2.length = p3
      := by simp [acc2, hlm2, hlen1, p3]; omega
    have hinv2 : LpPreludeInv acc2 := (hinvt.append _).append _
    have hgetT2 : idxGetG acc2 tmIdx = some ft := by
      rw [idxGetG_append _ acc1 tmIdx (by omega), idxGetG_append _ accT tmIdx (by omega)]
      exact idxG_head_app ft [] rt (by simp only [accT, List.length_cons] at hlt; simp; omega)
    have hgetM1 : idxGetG acc2 (tmIdx + 1 + 23) = some fm1 := by
      rw [idxGetG_append _ acc1 _ (by omega)]
      exact idxG_head_app fm1 mm1 accT (by rw [hlt, hlm1])
    have hgetM2 : idxGetG acc2 (tmIdx + 1 + 24 + 23) = some fm2 := idxG_head_app fm2 mm2 acc1 (by rw
      [hlen1, hlm2])
    have hfZ : ∃ z5 mZ, FoldI evalLpFunI [mk2 4 14 20, mk2 2 (tmIdx+1+23) (tmIdx+1+24+23), mk2 2
      tmIdx (p3+1),
        mk2 3 (p3+2) p3, mkc c0, mk2 2 (p3+3) (p3+4)] ([] ++ acc2) = some ((z5 :: mZ) ++ acc2) ∧
        (∀ x, z5 x = ft x + (fm1 x + fm2 x) - 2 * sol0 + (qrToQ c0 : ℝ)) := by
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, idxG_app_lt' hlen2,
            idxG_app_off hlen2, idxG_app_base hlen2,
         nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
           Nat.reduceAdd, Nat.reduceSub,
         hgetT2, hgetM1, hgetM2, hinv2.hc2, hinv2.hSol0]
      exact ⟨_, _, rfl, fun _ => rfl⟩
    obtain ⟨z5, mZ, hZ, hz5⟩ := hfZ; simp only [List.nil_append] at hZ
    exact ⟨z5, mZ ++ acc2, by simpa only [List.append_assoc, List.cons_append, Fin.val_zero,
      Fin.val_one, Fin.val_two, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from
      rfl] using fold_append_chain (fold_append_chain (fold_append_chain hft hfm1) hfm2) hZ,
      fun x hx => by rw [hz5 x, hft_eq x hx, hfm1_eq x, hfm2_eq x]; rfl⟩
  · intro h; exact absurd rfl h

theorem fold_mkW4b2565Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) (hdelta : ∀ x, (tBox root).mem x → 0 <
      deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b2565Nodes c0 sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b2565Nodes c0 sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
        (flatTerm2Val 0 0 1 5 x + mud222Val 0 2 4 x) - sol0 + (qrToQ c0 : ℝ)) := by
  revert hne; unfold mkW4b2565Nodes; split
  · rename_i s0 s1 s2 s3 f0 f1 f2 f3 e0 e1 e2 e3 m0 m1 m2 m3; intro _; dsimp only
    obtain ⟨ft, rt, hft, hlt, hinvt, hft_eq⟩ := fold_eulerTaumPureBlock hcoord hdelta hlo0 hu1 hu2
      hu3 hea sig htag s0 s1 s2 s3
    set accT := ft :: rt; set tmIdx := (eulerTaumPureBlock sig s0 s1 s2 s3).2; have h24 : 24 ≤ tmIdx
      + 1 := hlt ▸ hinvt.hlen
    obtain ⟨ff1, mf1, hff1, hlf1, hff1_eq⟩ := fold_flatTerm2Block ⟨0, 0⟩ 0 1 5 f0 f1 f2 f3 e0 e1 e2
      e3 accT hinvt; rw [hlt] at hff1
    set acc1 := (ff1 :: mf1) ++ accT
    have hlen1 : acc1.length = tmIdx + 1 + 28 := by
      simp [acc1,
      hlf1, hlt]
      omega
    obtain ⟨fm, mm, hfm, hlm, hfm_eq⟩ := fold_mud222Block 0 2 4 m0 m1 m2 m3 acc1 (hinvt.append _)
    rw [hlen1] at hfm
    set acc2 := (fm :: mm) ++ acc1; set p3 := tmIdx + 1 + 28 + 24; have hlen2 : acc2.length = p3 :=
      by simp [acc2, hlm, hlen1, p3]; omega
    have hinv2 : LpPreludeInv acc2 := (hinvt.append _).append _
    have hgetT2 : idxGetG acc2 tmIdx = some ft := by
      rw [idxGetG_append _ acc1 tmIdx (by omega), idxGetG_append _ accT tmIdx (by omega)]
      exact idxG_head_app ft [] rt (by simp only [accT, List.length_cons] at hlt; simp; omega)
    have hgetF1 : idxGetG acc2 (tmIdx + 1 + 27) = some ff1 := by
      rw [idxGetG_append _ acc1 _ (by omega)]
      exact idxG_head_app ff1 mf1 accT (by rw [hlt, hlf1])
    have hgetM : idxGetG acc2 (tmIdx + 1 + 28 + 23) = some fm := idxG_head_app fm mm acc1 (by rw
      [hlen1, hlm])
    have hfZ : ∃ z4 mZ, FoldI evalLpFunI [mk2 2 (tmIdx+1+27) (tmIdx+1+28+23), mk2 2 tmIdx p3,
        mk2 3 (p3+1) 20, mkc c0, mk2 2 (p3+2) (p3+3)] ([] ++ acc2) = some ((z4 :: mZ) ++ acc2) ∧
        (∀ x, z4 x = ft x + (ff1 x + fm x) - sol0 + (qrToQ c0 : ℝ)) := by
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, idxG_app_lt' hlen2,
            idxG_app_off hlen2, idxG_app_base hlen2,
         nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
           Nat.reduceAdd, Nat.reduceSub,
         hgetT2, hgetF1, hgetM, hinv2.hSol0]
      exact ⟨_, _, rfl, fun _ => rfl⟩
    obtain ⟨z4, mZ, hZ, hz4⟩ := hfZ; simp only [List.nil_append] at hZ
    exact ⟨z4, mZ ++ acc2, by simpa only [List.append_assoc, List.cons_append, Fin.val_zero,
      Fin.val_one, Fin.val_two, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from
      rfl] using fold_append_chain (fold_append_chain (fold_append_chain hft hff1) hfm) hZ,
      fun x hx => by rw [hz4 x, hft_eq x hx, hff1_eq x, hfm_eq x, show (qrToQ ⟨0, 0⟩ : ℝ) = 0 by
        simp [qrToQ_eq_real]]; rfl⟩
  · intro h; exact absurd rfl h

theorem fold_mkW4b1008Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) (hdelta : ∀ x, (tBox root).mem x → 0 <
      deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (cLin : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b1008Nodes cLin sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b1008Nodes cLin sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
        ((705 / 1000 : ℝ) * flatTerm2Val 20 0 2 4 x + flatTerm2Val 0 0 1 5 x) +
        ((qrToQ cLin : ℝ) - (447 / 10000 : ℝ) * (x 0 + x 2))) := by
  revert hne; unfold mkW4b1008Nodes; split
  · rename_i s0 s1 s2 s3 f0 f1 f2 f3 e0 e1 e2 e3 g0 g1 g2 g3 h0 h1 h2 h3; intro _; dsimp only
    obtain ⟨ft, rt, hft, hlt, hinvt, hft_eq⟩ := fold_eulerTaumPureBlock hcoord hdelta hlo0 hu1 hu2
      hu3 hea sig htag s0 s1 s2 s3
    set accT := ft :: rt; set tmIdx := (eulerTaumPureBlock sig s0 s1 s2 s3).2; have h24 : 24 ≤ tmIdx
      + 1 := hlt ▸ hinvt.hlen
    obtain ⟨ff1, mf1, hff1, hlf1, hff1_eq⟩ := fold_flatTerm2Block ⟨20, 0⟩ 0 2 4 f0 f1 f2 f3 e0 e1 e2
      e3 accT hinvt; rw [hlt] at hff1
    set acc1 := (ff1 :: mf1) ++ accT; set p2 := tmIdx + 1 + 28; have hlen1 : acc1.length = p2 := by
      simp [acc1, hlf1, hlt, p2]; omega
    have hgetF1 : idxGetG acc1 (tmIdx + 1 + 27) = some ff1 := idxG_head_app ff1 mf1 accT (by rw
      [hlt, hlf1])
    set sc1 : (Fin 6 → ℝ) → ℝ := fun x => (qrToQ ⟨705, 999⟩ : ℝ) * ff1 x
    have hfSc : FoldI evalLpFunI [mkc ⟨705, 999⟩, mk2 4 p2 (tmIdx+1+27)] acc1 = some ([sc1, fun _ =>
      (qrToQ ⟨705, 999⟩ : ℝ)] ++ acc1) := by
      rw [show acc1 = [] ++ acc1 from rfl]
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, idxG_app_lt' hlen1,
            idxG_app_base hlen1,
         nthOptG_zero, List.length_cons, List.length_nil, Nat.sub_self, hgetF1]; rfl
    set acc2 := [sc1, fun _ => (qrToQ ⟨705, 999⟩ : ℝ)] ++ acc1; set p3 := p2 + 2; have hlen2 :
      acc2.length = p3 := by simp [acc2, hlen1, p3]
    obtain ⟨ff2, mf2, hff2, hlf2, hff2_eq⟩ := fold_flatTerm2Block ⟨0, 0⟩ 0 1 5 g0 g1 g2 g3 h0 h1 h2
      h3 acc2 ((hinvt.append _).append _); rw [hlen2] at hff2
    set acc3 := (ff2 :: mf2) ++ acc2; set p4 := p3 + 28
    have hlen3 : acc3.length = p4 := by
      simp [acc3, hlf2, hlen2, p4]
      omega
    have hinv3 : LpPreludeInv acc3 := ((hinvt.append _).append _).append _
    have hgetT3 : idxGetG acc3 tmIdx = some ft := by
      rw [idxGetG_append _ acc2 tmIdx (by omega), idxGetG_append _ acc1 tmIdx (by omega),
        idxGetG_append _ accT tmIdx (by omega)]
      exact idxG_head_app ft [] rt (by simp only [accT, List.length_cons] at hlt; simp; omega)
    have hgetSc : idxGetG acc3 (p2 + 1) = some sc1 := by
      rw [idxGetG_append _ acc2 _ (by omega)]
      exact idxG_head_app sc1 [_] acc1 (by simp [hlen1])
    have hgetF2 : idxGetG acc3 (p3 + 27) = some ff2 := idxG_head_app ff2 mf2 acc2 (by rw [hlen2,
      hlf2])
    have hy0 := inv_hy0 hinv3; have hy2 := inv_hy2 hinv3
    have hfZ : ∃ z7 mZ, FoldI evalLpFunI [mkc cLin, mkc ⟨447, 9999⟩, mk2 2 0 2, mk2 4 (p4+1) (p4+2),
        mk2 3 p4 (p4+3), mk2 2 (p2+1) (p3+27), mk2 2 tmIdx (p4+5), mk2 2 (p4+6) (p4+4)] ([] ++ acc3)
          = some ((z7 :: mZ) ++ acc3) ∧
        (∀ x, z7 x = ft x + (sc1 x + ff2 x) + ((qrToQ cLin : ℝ) - (qrToQ ⟨447, 9999⟩ : ℝ) * (x 0 + x
          2))) := by
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, idxG_app_lt' hlen3,
            idxG_app_off hlen3, idxG_app_base hlen3,
         nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
           Nat.reduceAdd, Nat.reduceSub,
         hy0, hy2, hgetT3, hgetSc, hgetF2]
      exact ⟨_, _, rfl, fun _ => rfl⟩
    obtain ⟨z7, mZ, hZ, hz7⟩ := hfZ; simp only [List.nil_append] at hZ
    refine ⟨z7, mZ ++ acc3,
      by simpa only [List.append_assoc, List.cons_append, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl] using
        fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hft hff1) hfSc)
        hff2) hZ,
      fun x hx => ?_⟩
    rw [hz7 x, hft_eq x hx]; dsimp only [sc1]; rw [hff1_eq x, hff2_eq x]
    rw [show (qrToQ ⟨20, 0⟩ : ℝ) = 20 by simp [qrToQ_eq_real], show (qrToQ ⟨0, 0⟩ : ℝ) = 0 by simp
      [qrToQ_eq_real],
        show (qrToQ ⟨705, 999⟩ : ℝ) = 705 / 1000 by simp [qrToQ_eq_real]; norm_num,
        show (qrToQ ⟨447, 9999⟩ : ℝ) = 447 / 10000 by simp [qrToQ_eq_real]; norm_num]; rfl
  · intro h; exact absurd rfl h

/-! ## 3. Wave W5b DAG Vocabulary & Fold Soundness (`x4StarGt`, `scoutTaum`, `d234Lt`) -/

theorem vocab_mkX4StarGtNodes (inv1pCtan lbSq : QR) (tags : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkX4StarGtNodes inv1pCtan lbSq tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkX4StarGtNodes; split
  · refine vocab_list vocab_lpPrelude ?_; simp [mk2, mkc, mks]
  · intro _ h; cases h

theorem vocab_atanShiftedBlock (num den tag base : Nat) :
    ∀ nd ∈ atanShiftedBlock num den tag base, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold atanShiftedBlock; match tag with | 0 | 1 | 2 | _ + 3 => simp [mk2]

theorem vocab_mkScoutTaumNodes (cTan cTau : QR) (dih1Mode sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkScoutTaumNodes cTan cTau dih1Mode sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkScoutTaumNodes; split
  · dsimp only
    refine vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list
      (vocab_list vocab_lpPrelude ?_) ?_) (vocab_atanShiftedBlock _ _ _ _)) (vocab_atanShiftedBlock
        _ _ _ _))
      (vocab_rho _ _)) (vocab_rho _ _)) (vocab_rho _ _)) ?_
    · simp [mk2, mkc, mks]
    · match dih1Mode with | 0 | 1 | _ + 2 => simp [mk2]
    · simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkD234LtNodes (thresh : QR) (tags : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkD234LtNodes thresh tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkD234LtNodes
  refine vocab_list (vocab_list (vocab_list vocab_lpPrelude ?_) (vocab_deltaFromABlock _ _ _ _ _ _
    _)) ?_ <;> simp [mk2, mkc]

/-- Real signed margin for the lower bound on the starred fourth squared edge. -/
noncomputable def x4StarGtVal (inv1pCtan lbSq : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
  let x5 := x 4 * x 4; let x6 := x 5 * x 5
  let p135 := x1 + x3 - x5; let p126 := x1 + x2 - x6
  2 * x1 * (x2 + x3 - lbSq) - p126 * p135 -
    Real.sqrt (4 * x1 * x2 - p126 * p126) * Real.sqrt (4 * x1 * x3 - p135 * p135) * Real.sqrt
      inv1pCtan

theorem vocab_mkX4StarLtNodes (inv1pCtan ubSq : QR) (tags : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkX4StarLtNodes inv1pCtan ubSq tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd; unfold mkX4StarLtNodes at hnd
  cases h : mkX4StarGtNodes inv1pCtan ubSq tags sqrts with
  | nil => rw [h] at hnd; simp at hnd
  | cons _ _ =>
    rw [h] at hnd; rcases List.mem_append.mp hnd with h1 | h2
    · exact vocab_mkX4StarGtNodes inv1pCtan ubSq tags sqrts nd (h ▸ h1)
    · simp only [List.mem_singleton] at h2; subst h2; simp [mk2]

theorem fold_mkX4StarGtNodes_aux (inv1pCtan lbSq : QR) (tags : Nat) (sqrts : List QR)
    (hne : mkX4StarGtNodes inv1pCtan lbSq tags sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkX4StarGtNodes inv1pCtan lbSq tags sqrts) [] = some (ff :: fs) ∧
      fs.length = 49 ∧ idxGetG (ff :: fs) 12 = some (fun _ => 0) ∧
      (∀ x, ff x = x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ lbSq : ℝ) x) := by
  revert hne; unfold mkX4StarGtNodes; split
  · rename_i u0 u1 u2 u3 v0 v1 v2 v3 c0 c1 c2 c3; intro _
    obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
    have hx0 := inv_hx0 hinv0; have hx1 := inv_hx1 hinv0; have hx2 := inv_hx2 hinv0; have hx4 :=
      inv_hx4 hinv0; have hx5 := inv_hx5 hinv0
    have hR : ∃ ff m, FoldI evalLpFunI
        [mk2 2 6 8, mk2 3 24 10, mk2 2 6 7, mk2 3 26 11, mk2 4 16 6, mk2 4 28 7, mk2 4 27 27, mk2 3
            29 30,
         mk2 4 16 6, mk2 4 32 8, mk2 4 25 25, mk2 3 33 34, mks 31 u0 u1 u2 u3, mks 35 v0 v1 v2 v3,
         mk2 4 36 37, mkc inv1pCtan, mks 39 c0 c1 c2 c3, mk2 4 38 40, mk2 4 14 6, mk2 2 7 8, mkc
           lbSq,
         mk2 3 43 44, mk2 4 42 45, mk2 4 27 25, mk2 3 46 47, mk2 3 48 41] ([] ++ acc0) = some ((ff
           :: m) ++ acc0) ∧
        m.length = 25 ∧ (∀ x, ff x = x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ lbSq : ℝ) x) := by
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, mks, idxG_app_lt' hlen0,
            idxG_app_ge hlen0,
         nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
           Nat.reduceAdd, Nat.reduceSub,
         hx0, hx1, hx2, hx4, hx5, hinv0.hc2, hinv0.hc4]
      exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
    obtain ⟨ff, m, hf, hm, hval⟩ := hR; simp only [List.nil_append] at hf
    exact ⟨ff, m ++ acc0, fold_append_chain hfold0 hf, by simp [hm, hlen0],
      by rw [show ff :: (m ++ acc0) = (ff :: m) ++ acc0 from rfl, idxGetG_append _ acc0 12 (by
        omega), hinv0.hc0], hval⟩
  · intro h; exact absurd rfl h

theorem fold_mkX4StarGtNodes (inv1pCtan lbSq : QR) (tags : Nat) (sqrts : List QR)
    (hne : mkX4StarGtNodes inv1pCtan lbSq tags sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkX4StarGtNodes inv1pCtan lbSq tags sqrts) [] = some (ff :: fs) ∧
      (∀ x, ff x = x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ lbSq : ℝ) x) :=
  let ⟨ff, fs, hf, _, _, hv⟩ := fold_mkX4StarGtNodes_aux inv1pCtan lbSq tags sqrts hne; ⟨ff, fs, hf,
    hv⟩

theorem fold_mkX4StarLtNodes (inv1pCtan ubSq : QR) (tags : Nat) (sqrts : List QR)
    (hne : mkX4StarLtNodes inv1pCtan ubSq tags sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkX4StarLtNodes inv1pCtan ubSq tags sqrts) [] = some (ff :: fs) ∧
      (∀ x, ff x = -x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ ubSq : ℝ) x) := by
  have hgt_ne : mkX4StarGtNodes inv1pCtan ubSq tags sqrts ≠ [] := fun h0 => by
    unfold mkX4StarLtNodes at hne
    rw [h0] at hne
    exact hne rfl
  have hlt_eq : mkX4StarLtNodes inv1pCtan ubSq tags sqrts = mkX4StarGtNodes inv1pCtan ubSq tags
    sqrts ++ [mk2 3 12 49] := by
    unfold mkX4StarLtNodes
    cases h : mkX4StarGtNodes inv1pCtan ubSq tags sqrts with
    | nil => exact absurd h hgt_ne
    | cons _ _ => rfl
  rw [hlt_eq]; obtain ⟨f0, fs, hf, hlen, h12, hval⟩ := fold_mkX4StarGtNodes_aux inv1pCtan ubSq tags
    sqrts hgt_ne
  have h49 : idxGetG (f0 :: fs) 49 = some f0 := by unfold idxGetG; rw [List.length_cons, hlen]; simp
    [nthOptG]
  exact ⟨fun x => (0 : ℝ) - f0 x, f0 :: fs, fold_append_chain hf (fold_cons_eq (by simp only
    [evalLpFunI, evalLpFun, mk2, h12, h49]) rfl),
    fun x => by dsimp only; rw [hval x]; ring⟩

theorem fold_atanShiftedBlock {root : CBox6} (num den tag : Nat)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (fNum fDen : (Fin 6 → ℝ) → ℝ) (hinv : LpPreludeInv acc)
    (hnum : idxGetG acc num = some fNum) (hnuml : num < acc.length)
    (hden : idxGetG acc den = some fDen) (hdenl : den < acc.length)
    (hdenP : ∀ x, (tBox root).mem x → 0 < fDen x)
    (htag1 : tag = 1 → ∀ x, (tBox root).mem x → 0 < fNum x + fDen x)
    (htag2 : tag = 2 → ∀ x, (tBox root).mem x → 0 < fDen x - fNum x)
    (htag3 : tag ≠ 3 ∧ tag < 4) :
    ∃ (fA : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (atanShiftedBlock num den tag acc.length) acc = some (fA :: more ++ acc) ∧
      (fA :: more).length = (atanShiftedBlock num den tag acc.length).length ∧
      (∀ x, (tBox root).mem x → fA x = Real.pi / 2 - Real.arctan (fNum x / fDen x)) := by
  set base := acc.length; have h24 : 24 ≤ base := hinv.hlen; have hbEq : acc.length = base := rfl
  match tag with
  | 0 =>
    unfold atanShiftedBlock; rw [show acc = [] ++ acc from rfl]
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt' hbEq, idxG_app_off
          hbEq, idxG_app_base hbEq,
       nthOptG_zero, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd,
         Nat.reduceSub, hnum, hden, hinv.hPi2]
    exact ⟨_, _, rfl, rfl, fun _ _ => by simp only [div_eq_mul_inv]⟩
  | 1 =>
    unfold atanShiftedBlock; rw [show acc = [] ++ acc from rfl]
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt' hbEq, idxG_app_off
          hbEq, idxG_app_base hbEq,
       nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
         Nat.reduceAdd, Nat.reduceSub, hnum, hden, hinv.hPi4]
    refine ⟨_, _, rfl, rfl, fun x hx => ?_⟩
    have hd := hdenP x hx; have hs := htag1 rfl x hx
    have hsh := arctan_shift_hi (show -1 < fNum x / fDen x by rw [lt_div_iff₀ hd]; linarith)
    have harg : (fNum x - fDen x) * (fNum x + fDen x)⁻¹ = (fNum x / fDen x - 1) * (fNum x / fDen x +
      1)⁻¹ := by
      have : fNum x / fDen x + 1 ≠ 0 := by rw [div_add_one (ne_of_gt hd)]; exact ne_of_gt (div_pos
        hs hd)
      field_simp [ne_of_gt hd, ne_of_gt hs]
    rw [harg]; linarith
  | 2 =>
    unfold atanShiftedBlock; rw [show acc = [] ++ acc from rfl]
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt' hbEq, idxG_app_off
          hbEq, idxG_app_base hbEq,
       nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
         Nat.reduceAdd, Nat.reduceSub, hnum, hden, hinv.hPi2, hinv.hPi4]
    refine ⟨_, _, rfl, rfl, fun x hx => ?_⟩
    have hd := hdenP x hx; have hs := htag2 rfl x hx
    have hneg : -1 < -(fNum x / fDen x) := by
      have := (div_lt_one hd).mpr (show fNum x < fDen x by linarith)
      linarith
    have hsh := arctan_shift_hi hneg
    rw [Real.arctan_neg] at hsh
    have harg : (-(fNum x / fDen x) - 1) * (-(fNum x / fDen x) + 1)⁻¹ = -((fNum x + fDen x) * (fDen
      x - fNum x)⁻¹) := by
      have h1 : -(fNum x / fDen x) + 1 ≠ 0 := fun h => ne_of_gt hs (by
        have := congrArg (· * fDen x) h
        field_simp at this
        linarith)
      field_simp [ne_of_gt hd, ne_of_gt hs, show -fNum x + fDen x ≠ 0 by linarith]; ring
    rw [harg, Real.arctan_neg] at hsh; linarith
  | _ + 3 => omega

/-- Real face-score expression of the scout certificate. -/
noncomputable def scoutTaumVal (cTan cTau : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
  let x5 := x 4 * x 4; let x6 := x 5 * x 5
  let p135 := x1 + x3 - x5; let p126 := x1 + x2 - x6
  let s126 := Real.sqrt (4 * x1 * x2 - p126 * p126)
  let s135 := Real.sqrt (4 * x1 * x3 - p135 * p135)
  let scp1 := Real.sqrt (1 + cTan); let twoSc := 2 * Real.sqrt cTan
  let num2 := scp1 * (p135 * s126) - p126 * s135
  let den2 := twoSc * (x 0 * x 1) * s135
  let num3 := scp1 * (p126 * s135) - p135 * s126
  let den3 := twoSc * (x 0 * x 2) * s126
  let dih1 := Real.arctan (Real.sqrt cTan)
  let dih2 := Real.pi / 2 - Real.arctan (num2 / den2)
  let dih3 := Real.pi / 2 - Real.arctan (num3 / den3)
  rho (x 0) * dih1 + rho (x 1) * dih2 + rho (x 2) * dih3 - (Real.pi + sol0) - cTau

private noncomputable abbrev scS126 (x : Fin 6 → ℝ) : ℝ :=
  Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1
    * x 1 - x 5 * x 5))
private noncomputable abbrev scS135 (x : Fin 6 → ℝ) : ℝ :=
  Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2
    * x 2 - x 4 * x 4))

private theorem fold_scoutHead31 (cTan : QR) (u0 u1 u2 u3 v0 v1 v2 v3 p0 p1 p2 p3 q0 q1 q2 q3 : QR)
    (acc0 : List ((Fin 6 → ℝ) → ℝ)) (hlen0 : acc0.length = 24) (hinv0 : LpPreludeInv acc0) :
    ∃ mH : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI
        [mk2 2 6 8, mk2 3 24 10, mk2 2 6 7, mk2 3 26 11, mk2 4 16 6, mk2 4 28 7, mk2 4 27 27, mk2 3
            29 30,
         mk2 4 16 6, mk2 4 32 8, mk2 4 25 25, mk2 3 33 34, mks 31 u0 u1 u2 u3, mks 35 v0 v1 v2 v3,
         mkc (cTan.add ⟨1, 0⟩), mks 38 p0 p1 p2 p3, mkc cTan, mks 40 q0 q1 q2 q3,
         mk2 4 14 41, mk2 4 25 36, mk2 4 39 43, mk2 4 27 37, mk2 4 39 45, mk2 3 44 45,
         mk2 4 0 1, mk2 4 42 48, mk2 4 49 37, mk2 3 46 43, mk2 4 0 2, mk2 4 42 52, mk2 4 53 36] acc0
           = some (mH ++ acc0) ∧ mH.length = 31 ∧
      idxGetG (mH ++ acc0) 41 = some (fun _ => Real.sqrt (qrToQ cTan : ℝ)) ∧
      idxGetG (mH ++ acc0) 47 = some (fun x => Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 2
        * x 2 - x 4 * x 4) * scS126 x) -
        (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * scS135 x) ∧
      idxGetG (mH ++ acc0) 50 = some (fun x => 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 1) * scS135
        x) ∧
      idxGetG (mH ++ acc0) 51 = some (fun x => Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 1
        * x 1 - x 5 * x 5) * scS135 x) -
        (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * scS126 x) ∧
      idxGetG (mH ++ acc0) 54 = some (fun x => 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 2) * scS126
        x) := by
  have hcTanP1 : (qrToQ (cTan.add ⟨1, 0⟩) : ℝ) = 1 + (qrToQ cTan : ℝ) := by
    have hd1 : (cTan.d + 1) * (0 + 1) - 1 = cTan.d := by omega
    simp only [OxI.QR.add, qrToQ_eq_real, hd1]; push_cast; field_simp [show (cTan.d : ℝ) + 1 ≠ 0 by
      positivity]; ring
  have hy0 := inv_hy0 hinv0; have hy1 := inv_hy1 hinv0; have hy2 := inv_hy2 hinv0
  have hx0 := inv_hx0 hinv0; have hx1 := inv_hx1 hinv0; have hx2 := inv_hx2 hinv0; have hx4 :=
    inv_hx4 hinv0; have hx5 := inv_hx5 hinv0
  have hc2 := hinv0.hc2; have hc4 := hinv0.hc4
  have hget_lt : ∀ {m : List ((Fin 6 → ℝ) → ℝ)} (k : Nat) {f : (Fin 6 → ℝ) → ℝ},
      k < 24 → idxGetG acc0 k = some f → idxGetG (m ++ acc0) k = some f := by
    intro m k f hk hf; rw [idxG_app_lt' hlen0 hk]; exact hf
  have hget_ge : ∀ {m : List ((Fin 6 → ℝ) → ℝ)} (k : Nat) {f : (Fin 6 → ℝ) → ℝ},
      24 ≤ k → k < 24 + m.length → nthOptG m (m.length - 1 - (k - 24)) = some f →
      idxGetG (m ++ acc0) k = some f := by
    intro m k f h1 h2 hf; rw [idxG_app_ge hlen0 h1 h2]; exact hf
  have hfold : ∃ mH : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI
        [mk2 2 6 8, mk2 3 24 10, mk2 2 6 7, mk2 3 26 11, mk2 4 16 6, mk2 4 28 7, mk2 4 27 27, mk2 3
            29 30,
         mk2 4 16 6, mk2 4 32 8, mk2 4 25 25, mk2 3 33 34, mks 31 u0 u1 u2 u3, mks 35 v0 v1 v2 v3,
         mkc (cTan.add ⟨1, 0⟩), mks 38 p0 p1 p2 p3, mkc cTan, mks 40 q0 q1 q2 q3,
         mk2 4 14 41, mk2 4 25 36, mk2 4 39 43, mk2 4 27 37, mk2 4 39 45, mk2 3 44 45,
         mk2 4 0 1, mk2 4 42 48, mk2 4 49 37, mk2 3 46 43, mk2 4 0 2, mk2 4 42 52, mk2 4 53 36] ([]
           ++ acc0) = some (mH ++ acc0) ∧
      mH.length = 31 ∧
      idxGetG (mH ++ acc0) 41 = some (fun _ => Real.sqrt (qrToQ cTan : ℝ)) ∧
      idxGetG (mH ++ acc0) 47 = some (fun x => Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 2
        * x 2 - x 4 * x 4) * scS126 x) -
        (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * scS135 x) ∧
      idxGetG (mH ++ acc0) 50 = some (fun x => 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 1) * scS135
        x) ∧
      idxGetG (mH ++ acc0) 51 = some (fun x => Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 1
        * x 1 - x 5 * x 5) * scS135 x) -
        (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * scS126 x) ∧
      idxGetG (mH ++ acc0) 54 = some (fun x => 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 2) * scS126
        x) := by
    let f24 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 2 * x 2
    let f25 : (Fin 6 → ℝ) → ℝ := fun x => f24 x - x 4 * x 4
    let f26 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1
    let f27 : (Fin 6 → ℝ) → ℝ := fun x => f26 x - x 5 * x 5
    let f28 : (Fin 6 → ℝ) → ℝ := fun x => 4 * (x 0 * x 0)
    let f29 : (Fin 6 → ℝ) → ℝ := fun x => f28 x * (x 1 * x 1)
    let f30 : (Fin 6 → ℝ) → ℝ := fun x => f27 x * f27 x
    let f31 : (Fin 6 → ℝ) → ℝ := fun x => f29 x - f30 x
    let f32 : (Fin 6 → ℝ) → ℝ := fun x => 4 * (x 0 * x 0)
    let f33 : (Fin 6 → ℝ) → ℝ := fun x => f32 x * (x 2 * x 2)
    let f34 : (Fin 6 → ℝ) → ℝ := fun x => f25 x * f25 x
    let f35 : (Fin 6 → ℝ) → ℝ := fun x => f33 x - f34 x
    let f36 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f31 x)
    let f37 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (f35 x)
    let f38 : (Fin 6 → ℝ) → ℝ := fun _ => 1 + (qrToQ cTan : ℝ)
    let f39 : (Fin 6 → ℝ) → ℝ := fun _ => Real.sqrt (f38 fun _ => 0)
    let f40 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ cTan : ℝ)
    let f41 : (Fin 6 → ℝ) → ℝ := fun _ => Real.sqrt (f40 fun _ => 0)
    let f42 : (Fin 6 → ℝ) → ℝ := fun _ => 2 * f41 (fun _ => 0)
    let f43 : (Fin 6 → ℝ) → ℝ := fun x => f25 x * f36 x
    let f44 : (Fin 6 → ℝ) → ℝ := fun x => f39 x * f43 x
    let f45 : (Fin 6 → ℝ) → ℝ := fun x => f27 x * f37 x
    let f46 : (Fin 6 → ℝ) → ℝ := fun x => f39 x * f45 x
    let f47 : (Fin 6 → ℝ) → ℝ := fun x => f44 x - f45 x
    let f48 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 1
    let f49 : (Fin 6 → ℝ) → ℝ := fun x => f42 x * f48 x
    let f50 : (Fin 6 → ℝ) → ℝ := fun x => f49 x * f37 x
    let f51 : (Fin 6 → ℝ) → ℝ := fun x => f46 x - f43 x
    let f52 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 2
    let f53 : (Fin 6 → ℝ) → ℝ := fun x => f42 x * f52 x
    let f54 : (Fin 6 → ℝ) → ℝ := fun x => f53 x * f36 x
    let mH : List ((Fin 6 → ℝ) → ℝ) :=
      [f54, f53, f52, f51, f50, f49, f48, f47, f46, f45, f44, f43, f42, f41, f40, f39,
       f38, f37, f36, f35, f34, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24]
    refine ⟨mH, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · refine fold_step_add' (hget_lt 6 (by omega) hx0) (hget_lt 8 (by omega) hx2) ?_
      refine fold_step_sub' (hget_ge 24 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_lt 10 (by omega) hx4) ?_
      refine fold_step_add' (hget_lt 6 (by omega) hx0) (hget_lt 7 (by omega) hx1) ?_
      refine fold_step_sub' (hget_ge 26 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_lt 11 (by omega) hx5) ?_
      refine fold_step_mul' (hget_lt 16 (by omega) hc4) (hget_lt 6 (by omega) hx0) ?_
      refine fold_step_mul' (hget_ge 28 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_lt 7 (by omega) hx1) ?_
      refine fold_step_mul' (hget_ge 27 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 27 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_sub' (hget_ge 29 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 30 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_lt 16 (by omega) hc4) (hget_lt 6 (by omega) hx0) ?_
      refine fold_step_mul' (hget_ge 32 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_lt 8 (by omega) hx2) ?_
      refine fold_step_mul' (hget_ge 25 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 25 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_sub' (hget_ge 33 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 34 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_sqrt' (hget_ge 31 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_sqrt' (hget_ge 35 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_c' hcTanP1 ?_
      refine fold_step_sqrt' (hget_ge 38 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_c' rfl ?_
      refine fold_step_sqrt' (hget_ge 40 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_lt 14 (by omega) hc2) (hget_ge 41 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_ge 25 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 36 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_ge 39 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 43 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_ge 27 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 37 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_ge 39 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 45 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_sub' (hget_ge 44 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 45 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_lt 0 (by omega) hy0) (hget_lt 1 (by omega) hy1) ?_
      refine fold_step_mul' (hget_ge 42 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 48 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_ge 49 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 37 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_sub' (hget_ge 46 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 43 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_lt 0 (by omega) hy0) (hget_lt 2 (by omega) hy2) ?_
      refine fold_step_mul' (hget_ge 42 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 52 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      refine fold_step_mul' (hget_ge 53 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) (hget_ge 36 (by omega) (by
        simp only [List.length_cons, List.length_nil]
        omega) rfl) ?_
      exact foldI_nil_app
    · exact hget_ge 41 (by omega) (by simp only [List.length_cons, List.length_nil, mH]; omega) rfl
    · exact hget_ge 47 (by omega) (by simp only [List.length_cons, List.length_nil, mH]; omega) rfl
    · exact hget_ge 50 (by omega) (by simp only [List.length_cons, List.length_nil, mH]; omega) rfl
    · exact hget_ge 51 (by omega) (by simp only [List.length_cons, List.length_nil, mH]; omega) rfl
    · exact hget_ge 54 (by omega) (by simp only [List.length_cons, List.length_nil, mH]; omega) rfl
  simpa only [List.nil_append] using hfold

private theorem fold_3rho_pre (br : Nat) (acc3 : List ((Fin 6 → ℝ) → ℝ)) (hinv3 : LpPreludeInv acc3)
  (hlen3 : acc3.length = br) :
    ∃ mR, FoldI evalLpFunI (rhoBlock 0 br ++ rhoBlock 1 (br + 3) ++ rhoBlock 2 (br + 6)) acc3 = some
      (mR ++ acc3) ∧ mR.length = 9 ∧
      idxGetG (mR ++ acc3) (br + 2) = some (fun x => rho (x 0)) ∧
      idxGetG (mR ++ acc3) (br + 5) = some (fun x => rho (x 1)) ∧
      idxGetG (mR ++ acc3) (br + 8) = some (fun x => rho (x 2)) := by
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock_pre 0 acc3 hinv3; rw [hlen3] at hfr1
  set accR1 := ((fun x => rho (x 0)) :: mr1) ++ acc3
  have hlenR1 : accR1.length = br + 3 := by
    simp [accR1, hlr1, hlen3]
    omega
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock_pre 1 accR1 (hinv3.append _); rw [hlenR1] at hfr2
  set accR2 := ((fun x => rho (x 1)) :: mr2) ++ accR1; have hlenR2 : accR2.length = br + 6 := by
    simp [accR2, hlr2, hlenR1]; omega
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock_pre 2 accR2 ((hinv3.append _).append _)
  rw [hlenR2] at hfr3
  refine ⟨((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x => rho (x 0)) ::
    mr1),
    by simpa only [accR2, accR1, List.append_assoc, Fin.val_zero, Fin.val_one, Fin.val_two] using
      fold_append_chain (fold_append_chain hfr1 hfr2) hfr3,
    by simp [hlr1, hlr2, hlr3], ?_, ?_, ?_⟩
  · rw [show (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x => rho (x
    0)) :: mr1)) ++ acc3 =
        (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2)) ++ accR1 by simp [accR1,
            List.append_assoc],
        idxGetG_append _ accR1 _ (by omega)]; exact idxG_head_app _ mr1 acc3 (by omega)
  · rw [show (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x => rho (x
    0)) :: mr1)) ++ acc3 =
        ((fun x => rho (x 2)) :: mr3) ++ accR2 by simp [accR2, accR1, List.append_assoc],
        idxGetG_append _ accR2 _ (by omega)]; exact idxG_head_app _ mr2 accR1 (by omega)
  · rw [show (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x => rho (x
    0)) :: mr1)) ++ acc3 =
        ((fun x => rho (x 2)) :: mr3) ++ accR2 by simp [accR2, accR1, List.append_assoc]]
    exact idxG_head_app _ mr3 accR2 (by omega)

private def scoutD1Nodes : Nat → List (NNode 6)
  | 0 => [mk2 11 41 0]
  | 1 => [mk2 3 41 13, mk2 2 41 13, mk2 5 (55+1) 0, mk2 4 55 (55+2), mk2 11 (55+3) 0, mk2 2 18
    (55+4)]
  | _ => [mk2 5 41 0, mk2 11 55 0, mk2 3 17 (55+1)]

private theorem fold_scoutD1Nodes (dih1Mode : Nat) (cTan : QR) (hcPos : 0 < (qrToQ cTan : ℝ))
    (accH : List ((Fin 6 → ℝ) → ℝ)) (hlenH : accH.length = 55) (hinvH : LpPreludeInv accH)
    (hg41 : idxGetG accH 41 = some (fun _ => Real.sqrt (qrToQ cTan : ℝ))) :
    ∃ fd1 md1, FoldI evalLpFunI (scoutD1Nodes dih1Mode) accH = some (fd1 :: md1 ++ accH) ∧
      (fd1 :: md1).length = (scoutD1Nodes dih1Mode).length ∧ (∀ x, fd1 x = Real.arctan (Real.sqrt
        (qrToQ cTan : ℝ))) := by
  cases dih1Mode with
  | zero =>
    rw [show accH = [] ++ accH from rfl]
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [scoutD1Nodes, foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt' hlenH,
       List.length_cons, List.length_nil, Nat.zero_add,
       hg41]
    exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
  | succ m =>
    cases m with
    | zero =>
      rw [show accH = [] ++ accH from rfl]
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [scoutD1Nodes, foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt'
            hlenH, idxG_app_ge hlenH,
         nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
         Nat.reduceAdd, Nat.reduceSub, hg41, hinvH.hc1, hinvH.hPi4]
      exact ⟨_, _, rfl, rfl, fun _ => by
        have hsh := arctan_shift_hi (t := Real.sqrt (qrToQ cTan : ℝ)) (by
          linarith [Real.sqrt_nonneg (qrToQ cTan : ℝ)])
        rw [div_eq_mul_inv] at hsh; linarith⟩
    | succ _ =>
      rw [show accH = [] ++ accH from rfl]
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [scoutD1Nodes, foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt'
            hlenH, idxG_app_ge hlenH,
         nthOptG_zero, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
         Nat.reduceAdd, Nat.reduceSub, hg41, hinvH.hPi2]
      exact ⟨_, _, rfl, rfl, fun _ => by
        rw [Real.arctan_inv_of_pos (Real.sqrt_pos.mpr hcPos)]
        ring⟩

theorem fold_mkScoutTaumNodes {root : CBox6} (cTan cTau : QR) (dih1Mode sig : Nat) (sqrts : List QR)
    (hcPos : 0 < (qrToQ cTan : ℝ)) (ht2 : sig % 4 = 0 ∨ sig % 4 = 2) (ht3 : (sig / 4) % 4 = 0 ∨ (sig
      / 4) % 4 = 1)
    (hden2 : ∀ x, (tBox root).mem x →
      0 < 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 1) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0
          + x 2 * x 2 - x 4 * x 4)))
    (hden3 : ∀ x, (tBox root).mem x →
      0 < 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 2) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0
          + x 1 * x 1 - x 5 * x 5)))
    (hr2 : ∀ x, (tBox root).mem x →
      Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 2 * x 2 - x 4 * x 4) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0
          + x 1 * x 1 - x 5 * x 5))) -
      (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0
          + x 2 * x 2 - x 4 * x 4)) <
      2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 1) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0
          + x 2 * x 2 - x 4 * x 4)))
    (hr3 : ∀ x, (tBox root).mem x →
      0 < (Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 1 * x 1 - x 5 * x 5) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0
          + x 2 * x 2 - x 4 * x 4))) -
      (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0
          + x 1 * x 1 - x 5 * x 5))) +
      2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 2) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0
          + x 1 * x 1 - x 5 * x 5)))
    (hne : mkScoutTaumNodes cTan cTau dih1Mode sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkScoutTaumNodes cTan cTau dih1Mode sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = scoutTaumVal (qrToQ cTan : ℝ) (qrToQ cTau : ℝ) x) := by
  have hsq : ∃ u0 u1 u2 u3 v0 v1 v2 v3 p0 p1 p2 p3 q0 q1 q2 q3,
      sqrts = [u0, u1, u2, u3, v0, v1, v2, v3, p0, p1, p2, p3, q0, q1, q2, q3] := by
    match sqrts, hne with
    | [u0, u1, u2, u3, v0, v1, v2, v3, p0, p1, p2, p3, q0, q1, q2, q3], _ =>
      exact ⟨u0, u1, u2, u3, v0, v1, v2, v3, p0, p1, p2, p3, q0, q1, q2, q3, rfl⟩
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
    | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _], h
    | [_, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _], h
    | [_, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _], h
    | [_, _, _, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _, _, _], h
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], h
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h =>
      exact absurd rfl h
  rcases hsq with ⟨u0, u1, u2, u3, v0, v1, v2, v3, p0, p1, p2, p3, q0, q1, q2, q3, rfl⟩
  · dsimp only [mkScoutTaumNodes]
    obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
    obtain ⟨mH, hfH, hmH, hg41, hg47, hg50, hg51, hg54⟩ :=
      fold_scoutHead31 cTan u0 u1 u2 u3 v0 v1 v2 v3 p0 p1 p2 p3 q0 q1 q2 q3 acc0 hlen0 hinv0
    set accH := mH ++ acc0; have hlenH : accH.length = 55 := by simp [accH, hmH, hlen0]
    have hinvH : LpPreludeInv accH := hinv0.append mH
    set d1Nodes : List (NNode 6) := scoutD1Nodes dih1Mode
    have hd1 : ∃ fd1 md1, FoldI evalLpFunI d1Nodes accH = some (fd1 :: md1 ++ accH) ∧
        (fd1 :: md1).length = d1Nodes.length ∧ (∀ x, fd1 x = Real.arctan (Real.sqrt (qrToQ cTan :
          ℝ))) :=
      fold_scoutD1Nodes dih1Mode cTan hcPos accH hlenH hinvH hg41
    obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := hd1
    set acc1 := (fd1 :: md1) ++ accH; set b2 := 55 + d1Nodes.length
    have hlen1 : acc1.length = b2 := by simp only [acc1, List.length_append, hld1, hlenH, b2]; omega
    obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_atanShiftedBlock 47 50 (sig % 4) acc1 _ _
      (hinvH.append _)
      (by rw [idxGetG_append _ accH 47 (by omega), hg47]) (by omega)
      (by rw [idxGetG_append _ accH 50 (by omega), hg50]) (by omega) hden2
      (fun _ => by omega) (fun _ x hx => by linarith [hr2 x hx]) (by omega)
    rw [hlen1] at hfd2 hld2
    set acc2 := (fd2 :: md2) ++ acc1; set b3 := b2 + (atanShiftedBlock 47 50 (sig % 4) b2).length
    have hlen2 : acc2.length = b3 := by simp only [acc2, List.length_append, hld2, hlen1, b3]; omega
    obtain ⟨fd3, md3, hfd3, hld3, hfd3_eq⟩ := fold_atanShiftedBlock 51 54 ((sig / 4) % 4) acc2 _ _
      ((hinvH.append _).append _)
      (by rw [idxGetG_append _ acc1 51 (by omega), idxGetG_append _ accH 51 (by omega), hg51]) (by
        omega)
      (by rw [idxGetG_append _ acc1 54 (by omega), idxGetG_append _ accH 54 (by omega), hg54]) (by
        omega) hden3
      (fun _ => hr3) (fun _ => by omega) (by omega)
    rw [hlen2] at hfd3 hld3
    set acc3 := (fd3 :: md3) ++ acc2; set br := b3 + (atanShiftedBlock 51 54 ((sig / 4) % 4)
      b3).length
    have hlen3 : acc3.length = br := by simp only [acc3, List.length_append, hld3, hlen2, br]; omega
    have hinv3 : LpPreludeInv acc3 := ((hinvH.append _).append _).append _
    obtain ⟨mR, hfR, hmR, hget_r1, hget_r2, hget_r3⟩ := fold_3rho_pre br acc3 hinv3 hlen3
    set accR3 := mR ++ acc3; set bt := br + 9
    have hlenR3 : accR3.length = bt := by
      simp [accR3,
      hmR, hlen3, bt]
      omega
    have hinvR3 : LpPreludeInv accR3 := hinv3.append mR
    have hd1_pos : 0 < d1Nodes.length := by
      cases dih1Mode with
      | zero => simp [d1Nodes, scoutD1Nodes]
      | succ m => cases m <;> simp [d1Nodes, scoutD1Nodes]
    have hd2_pos : 0 < (atanShiftedBlock 47 50 (sig % 4) b2).length := by rcases ht2 with h | h <;>
      simp [h, atanShiftedBlock]
    have hd3_pos : 0 < (atanShiftedBlock 51 54 ((sig / 4) % 4) b3).length := by rcases ht3 with h |
      h <;> simp [h, atanShiftedBlock]
    set idx1 := 55 + d1Nodes.length - 1; set idx2 := b2 + (atanShiftedBlock 47 50 (sig % 4)
      b2).length - 1
    set idx3 := b3 + (atanShiftedBlock 51 54 ((sig / 4) % 4) b3).length - 1
    have hget_d1 : idxGetG accR3 idx1 = some fd1 := by
      rw [idxGetG_append _ acc3 _ (by omega), idxGetG_append _ acc2 _ (by omega), idxGetG_append _
        acc1 _ (by omega)]
      exact idxG_head_app fd1 md1 accH (by simp only [List.length_cons] at hld1; omega)
    have hget_d2 : idxGetG accR3 idx2 = some fd2 := by
      rw [idxGetG_append _ acc3 _ (by omega), idxGetG_append _ acc2 _ (by omega)]
      exact idxG_head_app fd2 md2 acc1 (by simp only [List.length_cons] at hld2; omega)
    have hget_d3 : idxGetG accR3 idx3 = some fd3 := by
      rw [idxGetG_append _ acc3 _ (by omega)]
      exact idxG_head_app fd3 md3 acc2 (by
        simp only [List.length_cons] at hld3
        omega)
    have hbt : idx1 < bt ∧ idx2 < bt ∧ idx3 < bt ∧ br + 2 < bt ∧ br + 5 < bt ∧ br + 8 < bt ∧ 24 ≤ bt
      := by
      dsimp only [idx1, idx2, idx3, bt, br, b3, b2]; omega
    have hfT : ∃ w8 mT, FoldI evalLpFunI [mk2 4 (br+2) idx1, mk2 4 (br+5) idx2, mk2 2 bt (bt+1),
        mk2 4 (br+8) idx3, mk2 2 (bt+2) (bt+3), mk2 2 19 20, mk2 3 (bt+4) (bt+5), mkc cTau, mk2 3
          (bt+6) (bt+7)] ([] ++ accR3) =
        some ((w8 :: mT) ++ accR3) ∧ (∀ x, w8 x = rho (x 0) * fd1 x + rho (x 1) * fd2 x + rho (x 2)
          * fd3 x - (Real.pi + sol0) - (qrToQ cTau : ℝ)) := by
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, idxG_app_lt' hlenR3,
            idxG_app_off hlenR3, idxG_app_base hlenR3,
         nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
           Nat.reduceAdd, Nat.reduceSub,
         hget_r1, hget_r2, hget_r3, hget_d1, hget_d2, hget_d3, hinvR3.hPi, hinvR3.hSol0]
      exact ⟨_, _, rfl, fun _ => rfl⟩
    obtain ⟨w8, mT, hT, hw8⟩ := hfT; simp only [List.nil_append, List.cons_append] at hT
    refine ⟨w8, mT ++ accR3, ?_, fun x hx => by
      rw [hw8 x, hfd1_eq x, hfd2_eq x hx, hfd3_eq x hx]
      rfl⟩
    dsimp only [d1Nodes, b2, b3, br, bt, idx1, idx2, idx3] at hfd1 hfd2 hfd3 hfR hT ⊢
    have hch := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfH) hfd1) hfd2) hfd3) hfR) hT
    cases dih1Mode with
    | zero => simpa only [scoutD1Nodes, List.append_assoc] using hch
    | succ m => cases m <;> simpa only [scoutD1Nodes, List.append_assoc] using hch

theorem fold_mkD234LtNodes (thresh : QR) (tags : Nat) (sqrts : List QR) :
    ∃ ff fs, FoldI evalLpFunI (mkD234LtNodes thresh tags sqrts) [] = some (ff :: fs) ∧
      (∀ x, ff x = (qrToQ thresh : ℝ) - deltaX (3969 / 625) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) 4 4)
        := by
  obtain ⟨fDx, acc2, hpre, hlen2, hdx⟩ := fold_deltaHead7 ⟨3969, 624⟩ 1 2 3
  have hg45 : idxGetG (fDx :: acc2) 45 = some fDx := idxG_head_app fDx [] acc2 (by
    simp at hlen2
    simp
    omega)
  have hfT : FoldI evalLpFunI [mkc thresh, mk2 3 46 45] ([] ++ (fDx :: acc2)) =
      some ([fun x => (qrToQ thresh : ℝ) - fDx x, fun _ => (qrToQ thresh : ℝ)] ++ (fDx :: acc2)) :=
        by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc, idxG_app_lt' hlen2,
          idxG_app_ge hlen2,
       nthOptG_zero, List.length_cons, List.length_nil, Nat.sub_self, hg45]
  simp only [List.nil_append] at hfT
  refine ⟨_, _, by unfold mkD234LtNodes; simpa only [List.append_assoc, List.cons_append,
    Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl] using fold_append_chain hpre hfT,
    fun x => ?_⟩
  rw [hdx x, show (qrToQ ⟨3969, 624⟩ : ℝ) = 3969 / 625 by simp [qrToQ_eq_real]; norm_num]

end Kepler.Nli.Tier1Diet.W64b5b
