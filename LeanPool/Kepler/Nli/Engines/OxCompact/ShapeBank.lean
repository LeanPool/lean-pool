/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.CoreSound

/-!
# Shape Bank

Kepler.Nli.Engines.OxCompact.ShapeBank — THE SHARED OX SHAPE BANK (replaces ALL ShapeG* + BridgeG* +
Boxes + Tree boilerplate for ALL 103 open Ox debts!).

Proves ONCE AND FOR ALL:
* `mkOxNodes_vocab`: every node emitted by `mkOxNodes cfg sig s0 s1 s2 s3` has op in `{0..7, 11}`.
* `mkOxNodes_eval`: for ANY debt `cfg : OxDebtCfg`, ANY 6-bit dihedral signature `sig : Nat`,
  and ANY `sqrt(Delta)` witness `(s0,s1,s2,s3)`, the real-function fold `FoldI evalOxFun6I`
  of `mkOxNodes` equals `oxGenFCfg cfg` pointwise on any root box satisfying `OxRootCond`.
* `checkLeafBatch_sound`: batch `List.all` soundness for `checkLeafBatch`.
* `checkCompactTree_sound` & `oxDebt_pos_of_compact`: master end-to-end theorem turning
  `checkOxRootB = true`, `checkLeafBatch = true` (across shards), and `checkCompactTree = true`
  directly into `∀ x, root.mem x → 0 < oxGenFCfg cfg x`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact

open Kepler.Text


private theorem some_eq_some_of_fun {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) :
    some f = some g := congrArg some (funext h)

/-! ## 2. Pure algebraic & analytic identities (proved ONCE!) -/

theorem arctan_shift_lo {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by simpa using ht)
  rw [Real.arctan_one, mul_one] at h
  have h' : Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.arctan ((t + 1) / (1 - t)) := by
    rw [div_eq_mul_inv]
  rw [h', ← h]; ring

theorem euler_deltaX_eq (x0 x1 x2 x3 x4 x5 : ℝ) :
    (((x0 * 4) * (x1 * x2) - x0 * ((x1 + x2 - x3) * (x1 + x2 - x3))
        - x1 * ((x0 + x2 - x4) * (x0 + x2 - x4))
        - x2 * ((x0 + x1 - x5) * (x0 + x1 - x5)))
      + ((x1 + x2 - x3) * (x0 + x2 - x4)) * (x0 + x1 - x5))
    = deltaX x0 x1 x2 x3 x4 x5 := by
  unfold deltaX; ring

theorem dX4_S_eq (x1 x2 x3 x4 x5 x6 : ℝ) :
    (x5 - x3) * (x2 - x6) + x1 * (((x1 + x2 + x3 + x4 + x5 + x6) - x1 * 2) - x4 * 3)
    = deltaX4 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX4; ring

/-- Tetrahedral discriminant evaluated at the squared ordinary edge lengths. -/
noncomputable def deltaXY (x : Fin 6 → ℝ) : ℝ :=
  deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)

/-- Sum the six squared edge coordinates. -/
noncomputable def sumX (x : Fin 6 → ℝ) : ℝ :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5

/-- Dihedral angle after applying the supplied edge-coordinate permutation. -/
noncomputable def dihYPerm (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  match k with
  | 0 => dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  | 1 => dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
  | 2 => dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)
  | 3 => dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1)
  | 4 => dihY (x 4) (x 0) (x 5) (x 1) (x 3) (x 2)
  | _ => dihY (x 5) (x 0) (x 4) (x 2) (x 3) (x 1)

private theorem fin6_mk0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl
private theorem fin6_mk1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl
private theorem fin6_mk2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl
private theorem fin6_mk3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl
private theorem fin6_mk4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl
private theorem fin6_mk5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

private theorem deltaX_perm_sym (k : Nat) (hk : k < 6) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := dihPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) =
      deltaXY x := by
  match k with
  | 0 =>
    dsimp [dihPerm, deltaXY]
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]
  | 1 | 2 | 3 | 4 | 5 =>
    dsimp [dihPerm, deltaXY]
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]
    unfold deltaX; ring
  | n + 6 => omega

private theorem sqrt_4_y2_delta {y d : ℝ} (hy : 0 < y) (_hd : 0 < d) :
    y * (Real.sqrt d * 2) = Real.sqrt (4 * (y * y) * d) := by
  have h4y : (0 : ℝ) ≤ 4 * (y * y) := by positivity
  rw [Real.sqrt_mul h4y d, show (4 : ℝ) * (y * y) = (2 * y) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  ring

private theorem bump_diff_eq (y0 y3 : ℝ) :
    bump (y0 / 2) - bump (y3 / 2) =
      ((y3 * (1 / 2) - 63 / 50) * (y3 * (1 / 2) - 63 / 50) -
       (y0 * (1 / 2) - 63 / 50) * (y0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ) := by
  unfold bump h0 hplus; ring

/-! ## 3. Prelude invariant & compositional fold of `preludeNodes` -/

/-- The invariant preserved across all appended blocks: `acc` has length ≥ 50 and
holds all prelude functions at indices `0..49`. -/
structure PreludeInv (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  hlen : 50 ≤ acc.length
  hy : ∀ i : Fin 6, OxI.idxGetG acc i.val = some (fun x => x i)
  hx : ∀ i : Fin 6, OxI.idxGetG acc (6 + i.val) = some (fun x => x i * x i)
  hc0 : OxI.idxGetG acc 12 = some (fun _ => (0 : ℝ))
  hc1 : OxI.idxGetG acc 13 = some (fun _ => (1 : ℝ))
  hc2 : OxI.idxGetG acc 14 = some (fun _ => (2 : ℝ))
  hc3 : OxI.idxGetG acc 15 = some (fun _ => (3 : ℝ))
  hsqrtD : OxI.idxGetG acc 38 = some (fun x => Real.sqrt (deltaXY x))
  hS : OxI.idxGetG acc 42 = some sumX
  hPi2 : OxI.idxGetG acc 43 = some (fun _ => Real.pi / 2)
  hPi4 : OxI.idxGetG acc 44 = some (fun _ => Real.pi / 4)
  h8Mm1 : OxI.idxGetG acc 45 = some (fun _ => 8 * mm1)
  h4Mm1Pi : OxI.idxGetG acc 46 = some (fun _ => 4 * mm1 / Real.pi)
  hGchi0 : OxI.idxGetG acc 47 = some (fun _ => gchi0R)
  hGchi1 : OxI.idxGetG acc 48 = some (fun _ => gchi1R)
  h2SqrtD : OxI.idxGetG acc 49 = some (fun x => Real.sqrt (deltaXY x) * 2)

theorem PreludeInv.hyN {acc : List ((Fin 6 → ℝ) → ℝ)} (h : PreludeInv acc)
    (j : Nat) (hj : j < 6) : OxI.idxGetG acc j = some (fun x => x ⟨j, hj⟩) :=
  h.hy ⟨j, hj⟩

theorem PreludeInv.append {acc : List ((Fin 6 → ℝ) → ℝ)} (h : PreludeInv acc)
    (more : List ((Fin 6 → ℝ) → ℝ)) : PreludeInv (more ++ acc) := by
  have hl : 50 ≤ acc.length := h.hlen
  refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [idxGetI_append more acc i.val (by omega)]; exact h.hy i
  · intro i; rw [idxGetI_append more acc (6 + i.val) (by omega)]; exact h.hx i
  · rw [idxGetI_append more acc 12 (by omega)]; exact h.hc0
  · rw [idxGetI_append more acc 13 (by omega)]; exact h.hc1
  · rw [idxGetI_append more acc 14 (by omega)]; exact h.hc2
  · rw [idxGetI_append more acc 15 (by omega)]; exact h.hc3
  · rw [idxGetI_append more acc 38 (by omega)]; exact h.hsqrtD
  · rw [idxGetI_append more acc 42 (by omega)]; exact h.hS
  · rw [idxGetI_append more acc 43 (by omega)]; exact h.hPi2
  · rw [idxGetI_append more acc 44 (by omega)]; exact h.hPi4
  · rw [idxGetI_append more acc 45 (by omega)]; exact h.h8Mm1
  · rw [idxGetI_append more acc 46 (by omega)]; exact h.h4Mm1Pi
  · rw [idxGetI_append more acc 47 (by omega)]; exact h.hGchi0
  · rw [idxGetI_append more acc 48 (by omega)]; exact h.hGchi1
  · rw [idxGetI_append more acc 49 (by omega)]; exact h.h2SqrtD

theorem fold_prelude (s0 s1 s2 s3 : OxI.QR) :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFun6I (preludeNodes s0 s1 s2 s3) [] = some acc0 ∧
      acc0.length = 50 ∧ PreludeInv acc0 := by
  -- Evaluate the 50-step fold directly by definitional unfolding of `Fold` and `evalOxFun6I`.
  -- `s0..s3` do not appear in `evalOxFun6I` (tag 6 only uses `nd.a = 37`).
  unfold preludeNodes mk2 mkc mks mk7
  dsimp only [FoldI, evalOxFun6I, evalNodeFunI, oxLit7R, OxI.idxGetG, OxI.nthOptG, List.length_cons,
    List.length_nil]
  refine ⟨_, rfl, rfl, ?_⟩
  have hq0 : (qrVal (⟨0, 0⟩ : OxI.QR) : ℝ) = 0 := by norm_num [qrVal]
  have hq1 : (qrVal (⟨1, 0⟩ : OxI.QR) : ℝ) = 1 := by norm_num [qrVal]
  have hq2 : (qrVal (⟨2, 0⟩ : OxI.QR) : ℝ) = 2 := by norm_num [qrVal]
  have hq3 : (qrVal (⟨3, 0⟩ : OxI.QR) : ℝ) = 3 := by norm_num [qrVal]
  have hq4 : (qrVal (⟨4, 0⟩ : OxI.QR) : ℝ) = 4 := by norm_num [qrVal]
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · simp [OxI.idxGetG, OxI.nthOptG, hq0]
  · simp [OxI.idxGetG, OxI.nthOptG, hq1]
  · simp [OxI.idxGetG, OxI.nthOptG, hq2]
  · simp [OxI.idxGetG, OxI.nthOptG, hq3]
  · refine some_eq_some_of_fun fun x => ?_
    simp only [hq4]; congr 1; exact euler_deltaX_eq _ _ _ _ _ _
  · refine some_eq_some_of_fun fun x => ?_
    unfold sumX
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]; ring
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · refine some_eq_some_of_fun fun x => ?_
    simp only [hq2, hq4]; congr 2; exact euler_deltaX_eq _ _ _ _ _ _

/-! ## 4. Compositional fold of `dihNodes` (ONE proof for all 6 perms × 2 modes!) -/

private theorem dihPerm_lt (k : Nat) (hk : k < 6) :
    let (i1, i2, i3, i4, i5, i6) := dihPerm k
    i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [dihPerm]
  | n + 6 => omega

private theorem dihPerm_sumX (k : Nat) (hk : k < 6) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := dihPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x := by
  match k with
  | 0 =>
    dsimp [dihPerm, sumX]
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]
  | 1 | 2 | 3 | 4 | 5 =>
    dsimp [dihPerm, sumX]
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]
    ring
  | n + 6 => omega

private theorem dihYPerm_eq (k : Nat) (hk : k < 6) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := dihPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = dihYPerm k x := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | n + 6 => omega

private theorem fold_shiftedDihTail (acc coreOut : List ((Fin 6 → ℝ) → ℝ))
    (hinv : PreludeInv acc) (n12 : (Fin 6 → ℝ) → ℝ) (hcoreLen : coreOut.length = 13)
    (hlookup : OxI.idxGetG (coreOut ++ acc) (acc.length + 12) = some n12) :
    let base := acc.length
    ∃ (result : (Fin 6 → ℝ) → ℝ) (tail : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I
        [mk2 2 (base + 12) 13, mk2 3 13 (base + 12), mk2 5 (base + 14) 0,
          mk2 4 (base + 13) (base + 15), mk2 11 (base + 16) 0, mk2 2 44 (base + 17)]
        (coreOut ++ acc) = some (result :: tail ++ (coreOut ++ acc)) ∧
      tail.length = 5 ∧
      ∀ x, result x = Real.pi / 4 + Real.arctan ((n12 x + 1) * (1 - n12 x)⁻¹) := by
  intro base
  have hbase : 50 ≤ base := hinv.hlen
  have get_old (m : List ((Fin 6 → ℝ) → ℝ)) (idx : ℕ) (hi : idx < 50) :
      OxI.idxGetG (m ++ acc) idx = OxI.idxGetG acc idx :=
    idxGetI_append m acc idx (by omega)
  have get_m (g : (Fin 6 → ℝ) → ℝ) (m : List ((Fin 6 → ℝ) → ℝ)) (j : ℕ)
      (hj : m.length = j) : OxI.idxGetG (g :: (m ++ acc)) (base + j) = some g := by
    have heq : base + j = (m ++ acc).length := by simp [base, hj]; omega
    rw [heq]
    exact idxGetI_cons_top g _
  set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
  set n14 : (Fin 6 → ℝ) → ℝ := fun x => 1 - n12 x
  set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
  set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
  set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
  set n18 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + n17 x
  have s13 : evalOxFun6I (coreOut ++ acc) (mk2 2 (base + 12) 13) = some n13 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [hlookup, get_old coreOut 13 (by omega), hinv.hc1]
    rfl
  have s14 : evalOxFun6I ((n13 :: coreOut) ++ acc) (mk2 3 13 (base + 12)) = some n14 := by
    have hb : OxI.idxGetG ((n13 :: coreOut) ++ acc) (base + 12) = some n12 := by
      rw [List.cons_append, idxGetI_cons_old _ _ _ (by simp [hcoreLen, base]; omega)]
      exact hlookup
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_old (n13 :: coreOut) 13 (by
      omega), hinv.hc1, hb]; rfl
  have s15 : evalOxFun6I ((n14 :: n13 :: coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
    have ha : OxI.idxGetG ((n14 :: n13 :: coreOut) ++ acc) (base + 14) = some n14 :=
      get_m n14 (n13 :: coreOut) _ (by simp [hcoreLen])
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha]; rfl
  have s16 : evalOxFun6I ((n15 :: n14 :: n13 :: coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) =
    some n16 := by
    have ha : OxI.idxGetG ((n15 :: n14 :: n13 :: coreOut) ++ acc) (base + 13) = some n13 := by
      rw [show (n15 :: n14 :: n13 :: coreOut) ++ acc = [n15, n14] ++ (n13 :: (coreOut ++ acc))
        from rfl,
          idxGetI_append [n15, n14] _ _ (by simp [hcoreLen, base]; omega)]
      exact get_m n13 coreOut _ (by simp [hcoreLen])
    have hb : OxI.idxGetG ((n15 :: n14 :: n13 :: coreOut) ++ acc) (base + 15) = some n15 :=
      get_m n15 (n14 :: n13 :: coreOut) _ (by simp [hcoreLen])
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
  have s17 : evalOxFun6I ((n16 :: n15 :: n14 :: n13 :: coreOut) ++ acc) (mk2 11 (base + 16) 0) =
    some n17 := by
    have ha : OxI.idxGetG ((n16 :: n15 :: n14 :: n13 :: coreOut) ++ acc) (base + 16) = some n16 :=
      get_m n16 (n15 :: n14 :: n13 :: coreOut) _ (by simp [hcoreLen])
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha]; rfl
  have s18 : evalOxFun6I ((n17 :: n16 :: n15 :: n14 :: n13 :: coreOut) ++ acc) (mk2 2 44 (base +
    17)) = some n18 := by
    have hb : OxI.idxGetG ((n17 :: n16 :: n15 :: n14 :: n13 :: coreOut) ++ acc) (base + 17) = some
      n17 :=
      get_m n17 (n16 :: n15 :: n14 :: n13 :: coreOut) _ (by simp [hcoreLen])
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_old _ 44 (by omega), hinv.hPi4,
      hb]; rfl
  refine ⟨n18, [n17, n16, n15, n14, n13],
    fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17
      (fold_cons_eq s18 rfl))))),
    rfl, fun _ => rfl⟩

/-- **One compositional lemma for all 6 dihedrals and both `plain`/`shift_lo` modes.** -/
theorem fold_dihNodes {cfg : OxDebtCfg} {root : CBox6} (hroot : OxRootCond cfg root)
    (k : Nat) (hk : k < 6) (shifted : Bool) (acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : PreludeInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (dihNodes k shifted acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (dihNodes k shifted acc.length).length ∧
      (∀ x, root.mem x → f_dih x = dihYPerm k x) := by
  have hlt := dihPerm_lt k hk
  unfold dihNodes
  generalize hperm : dihPerm k = tup at hlt ⊢
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  rcases hlt with ⟨h1, h2, h3, h4, h5, h6⟩
  set base := acc.length
  have hbase : 50 ≤ base := hinv.hlen
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      OxI.idxGetG (m ++ acc) j = some (fun x => x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetI_append m acc j (by omega)]; exact hinv.hy ⟨j, hj⟩
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      OxI.idxGetG (m ++ acc) (6 + j) = some (fun x => x ⟨j, hj⟩ * x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetI_append m acc (6 + j) (by omega)]; exact hinv.hx ⟨j, hj⟩
  -- Helper to step one node whose `evalOxFun6I` evaluates to `some f`
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 50 →
      OxI.idxGetG (m ++ acc) idx = OxI.idxGetG acc idx := fun m idx hi =>
    idxGetI_append m acc idx (by omega)
  -- Helper for looking up inside the freshly pushed `m` above `acc`
  have get_m : ∀ (f : (Fin 6 → ℝ) → ℝ) (m : List ((Fin 6 → ℝ) → ℝ)),
      OxI.idxGetG (f :: (m ++ acc)) (base + m.length) = some f := fun f m => by
    have heq : base + m.length = (m ++ acc).length := by simp [base]; omega
    rw [heq]; exact idxGetI_cons_top f (m ++ acc)
  -- Evaluate the 13 core nodes explicitly
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * x ⟨i1, h1⟩
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i2, h2⟩ * x ⟨i2, h2⟩
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i3, h3⟩ * x ⟨i3, h3⟩
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i4, h4⟩ * x ⟨i4, h4⟩
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i5, h5⟩ * x ⟨i5, h5⟩
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i6, h6⟩ * x ⟨i6, h6⟩
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => X5 x - X3 x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => X2 x - X6 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * 3
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * 2
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - n4 x
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n5 x - n3 x
  set n7 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * n6 x
  set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
  set n9 : (Fin 6 → ℝ) → ℝ := fun x => 0 - n8 x
  set n10 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2)
  set n11 : (Fin 6 → ℝ) → ℝ := fun x => (n10 x)⁻¹
  set n12 : (Fin 6 → ℝ) → ℝ := fun x => n9 x * n11 x
  set coreOut : List ((Fin 6 → ℝ) → ℝ) := [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
  have hcore : FoldI evalOxFun6I
      [mk2 3 (6 + i5) (6 + i3), mk2 3 (6 + i2) (6 + i6), mk2 4 base (base + 1),
       mk2 4 (6 + i4) 15, mk2 4 (6 + i1) 14, mk2 3 42 (base + 4), mk2 3 (base + 5) (base + 3),
       mk2 4 (6 + i1) (base + 6), mk2 2 (base + 2) (base + 7), mk2 3 12 (base + 8),
       mk2 4 i1 49, mk2 5 (base + 10) 0, mk2 4 (base + 9) (base + 11)] acc
      = some (coreOut ++ acc) := by
    have step0 : evalOxFun6I acc (mk2 3 (6 + i5) (6 + i3)) = some n0 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hinv.hx ⟨i5, h5⟩, hinv.hx ⟨i3, h3⟩];
        rfl
    have step1 : evalOxFun6I (n0 :: acc) (mk2 3 (6 + i2) (6 + i6)) = some n1 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      have ha : OxI.idxGetG (n0 :: acc) (6 + i2) = some X2 := get_x [n0] i2 h2
      have hb : OxI.idxGetG (n0 :: acc) (6 + i6) = some X6 := get_x [n0] i6 h6
      rw [ha, hb]; rfl
    have step2 : evalOxFun6I ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
      have ha : OxI.idxGetG ([n1, n0] ++ acc) base = some n0 := by
        rw [show [n1, n0] ++ acc = n1 :: (n0 :: acc) from rfl,
            idxGetI_cons_old _ _ _ (by simp [base]), idxGetI_cons_top]
      have hb : OxI.idxGetG ([n1, n0] ++ acc) (base + 1) = some n1 := get_m n1 [n0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have step3 : evalOxFun6I ([n2, n1, n0] ++ acc) (mk2 4 (6 + i4) 15) = some n3 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [get_x [n2, n1, n0] i4 h4, get_old [n2, n1, n0] 15 (by omega), hinv.hc3]; rfl
    have step4 : evalOxFun6I ([n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) 14) = some n4 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [get_x [n3, n2, n1, n0] i1 h1, get_old [n3, n2, n1, n0] 14 (by omega), hinv.hc2]; rfl
    have step5 : evalOxFun6I ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 42 (base + 4)) = some n5 := by
      have hb : OxI.idxGetG ([n4, n3, n2, n1, n0] ++ acc) (base + 4) = some n4 :=
        get_m n4 [n3, n2, n1, n0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [get_old [n4, n3, n2, n1, n0] 42 (by omega), hinv.hS, hb]; rfl
    have step6 : evalOxFun6I ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 5) (base + 3)) = some
      n6 := by
      have ha : OxI.idxGetG ([n5, n4, n3, n2, n1, n0] ++ acc) (base + 5) = some n5 :=
        get_m n5 [n4, n3, n2, n1, n0]
      have hb : OxI.idxGetG ([n5, n4, n3, n2, n1, n0] ++ acc) (base + 3) = some n3 := by
        rw [show [n5, n4, n3, n2, n1, n0] ++ acc = [n5, n4] ++ (n3 :: ([n2, n1, n0] ++ acc)) from
          rfl,
            idxGetI_append [n5, n4] _ _ (by simp [base])]
        exact get_m n3 [n2, n1, n0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have step7 : evalOxFun6I ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) (base + 6)) =
      some n7 := by
      have hb : OxI.idxGetG ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (base + 6) = some n6 :=
        get_m n6 [n5, n4, n3, n2, n1, n0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_x [n6, n5, n4, n3, n2, n1, n0]
        i1 h1, hb]; rfl
    have step8 : evalOxFun6I ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7))
      = some n8 := by
      have ha : OxI.idxGetG ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (base + 2) = some n2 := by
        rw [show [n7, n6, n5, n4, n3, n2, n1, n0] ++ acc = [n7, n6, n5, n4, n3] ++ (n2 :: ([n1, n0]
          ++ acc)) from rfl,
            idxGetI_append [n7, n6, n5, n4, n3] _ _ (by simp [base])]
        exact get_m n2 [n1, n0]
      have hb : OxI.idxGetG ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (base + 7) = some n7 :=
        get_m n7 [n6, n5, n4, n3, n2, n1, n0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have step9 : evalOxFun6I ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 12 (base + 8)) =
      some n9 := by
      have hb : OxI.idxGetG ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (base + 8) = some n8 :=
        get_m n8 [n7, n6, n5, n4, n3, n2, n1, n0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [get_old [n8, n7, n6, n5, n4, n3, n2, n1, n0] 12 (by omega), hinv.hc0, hb]; rfl
    have step10 : evalOxFun6I ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 i1 49) = some
      n10 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [get_y [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] i1 h1,
          get_old [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] 49 (by omega), hinv.h2SqrtD]; rfl
    have step11 : evalOxFun6I ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base +
      10) 0) = some n11 := by
      have ha : OxI.idxGetG ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (base + 10) =
        some n10 :=
        get_m n10 [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha]; rfl
    have step12 : evalOxFun6I ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4
      (base + 9) (base + 11)) = some n12 := by
      have ha : OxI.idxGetG ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (base + 9) =
        some n9 := by
        rw [show [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc =
              [n11, n10] ++ (n9 :: ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc)) from rfl,
            idxGetI_append [n11, n10] _ _ (by simp [base])]
        exact get_m n9 [n8, n7, n6, n5, n4, n3, n2, n1, n0]
      have hb : OxI.idxGetG ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (base + 11)
        = some n11 :=
        get_m n11 [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    exact fold_cons_eq step0 (fold_cons_eq step1 (fold_cons_eq step2 (fold_cons_eq step3
      (fold_cons_eq step4 (fold_cons_eq step5 (fold_cons_eq step6 (fold_cons_eq step7
      (fold_cons_eq step8 (fold_cons_eq step9 (fold_cons_eq step10 (fold_cons_eq step11
      (fold_cons_eq step12 rfl))))))))))))
  -- Pointwise identification of `n12 x` with `-deltaX4 / sqrt(4 * x1 * Delta)`
  have hn8_eq : ∀ x, n8 x = deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x) := by
    intro x
    have hS := dihPerm_sumX k hk x
    rw [hperm] at hS; dsimp only at hS
    simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4, dite_eq_left h5,
      dite_eq_left h6] at hS
    simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]
    rw [← hS]
    exact dX4_S_eq (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x)
  have hplain_eq : ∀ x, root.mem x → Real.pi / 2 + Real.arctan (n12 x) = dihYPerm k x := by
    intro x hx
    have hD50 := hroot.delta_ge50 x hx
    have hDpos : (0 : ℝ) < deltaXY x := by unfold deltaXY; linarith
    have hypos : (0 : ℝ) < x ⟨i1, h1⟩ := hroot.coord_pos x hx ⟨i1, h1⟩
    have hsym := deltaX_perm_sym k hk x
    rw [hperm] at hsym; dsimp only at hsym
    simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4, dite_eq_left h5,
      dite_eq_left h6] at hsym
    have hdy := dihYPerm_eq k hk x
    rw [hperm] at hdy; dsimp only at hdy
    simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4, dite_eq_left h5,
      dite_eq_left h6] at hdy
    rw [← hdy, dihY_eq_atn hypos (by rw [hsym]; exact hDpos), hsym]
    have hsq := sqrt_4_y2_delta hypos hDpos
    simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]
    rw [hsq]
  -- Split on `shifted = false` (plain) vs `shifted = true` (shift_lo)
  cases shifted
  · simp only [Bool.not_false, ↓reduceIte, fold_append, hcore, Option.bind_some]
    set n13 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n12 x)
    set n14 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + n13 x
    have s13 : evalOxFun6I (coreOut ++ acc) (mk2 11 (base + 12) 0) = some n13 := by
      have ha : OxI.idxGetG (coreOut ++ acc) (base + 12) = some n12 :=
        get_m n12 [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha]; rfl
    have s14 : evalOxFun6I (n13 :: (coreOut ++ acc)) (mk2 2 43 (base + 13)) = some n14 := by
      have ha : OxI.idxGetG (n13 :: (coreOut ++ acc)) 43 = some (fun _ => Real.pi / 2) := by
        rw [show n13 :: (coreOut ++ acc) = (n13 :: coreOut) ++ acc from rfl,
            get_old _ 43 (by omega)]; exact hinv.hPi2
      have hb : OxI.idxGetG (n13 :: (coreOut ++ acc)) (base + 13) = some n13 :=
        get_m n13 coreOut
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    refine ⟨n14, n13 :: coreOut, fold_cons_eq s13 (fold_cons_eq s14 rfl), rfl, fun x hx => hplain_eq
      x hx⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
    have hlookup : OxI.idxGetG (coreOut ++ acc) (base + 12) = some n12 :=
      get_m n12 [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
    obtain ⟨result, tail, hfold, hlength, hvalue⟩ :=
      fold_shiftedDihTail acc coreOut hinv n12 rfl hlookup
    refine ⟨result, tail ++ coreOut, ?_, ?_, ?_⟩
    · simpa only [List.cons_append, List.append_assoc] using hfold
    · change (result :: tail ++ coreOut).length = 19
      simp [hlength, coreOut]
    · intro x hx
      have hlt1 := hroot.shift_ok x hx k hk
      rw [hperm] at hlt1; dsimp only at hlt1
      simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4,
        dite_eq_left h5, dite_eq_left h6] at hlt1
      have ht_eq : n12 x =
          (-(deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x))) *
            (2 * x ⟨i1, h1⟩ * Real.sqrt (deltaXY x))⁻¹ := by
        simp only [n12, n9, n11, n10, hn8_eq x, zero_sub]
        congr 1; congr 1; ring
      have ht1 : n12 x < 1 := by rw [ht_eq]; exact hlt1
      rw [hvalue x, ← hplain_eq x hx]
      exact arctan_shift_lo ht1

/-! ## 5. Tail blocks (`dihAccBlock`, `bumpNodes`) & full `mkOxNodes_eval` -/

private theorem fold_dihAccBlock (isLin isZeroAxis : Bool) (k : Nat) (hk : k < 6)
    (negGIdx bIdx accIdx di : Nat) (negGV bV : ℝ)
    (accF dihF : (Fin 6 → ℝ) → ℝ) (acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : PreludeInv acc)
    (hnegG : OxI.idxGetG acc negGIdx = some (fun _ => negGV))
    (hb : OxI.idxGetG acc bIdx = some (fun _ => bV))
    (hacc : OxI.idxGetG acc accIdx = some accF)
    (hdi : OxI.idxGetG acc di = some dihF)
    (hnegG_lt : negGIdx < acc.length) (hb_lt : bIdx < acc.length)
    (hacc_lt : accIdx < acc.length) (hdi_lt : di < acc.length) :
    ∃ (f_out : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (dihAccBlock isLin isZeroAxis k negGIdx bIdx accIdx di acc.length) acc
        = some (f_out :: more ++ acc) ∧
      (f_out :: more).length =
        (dihAccBlock isLin isZeroAxis k negGIdx bIdx accIdx di acc.length).length ∧
      (∀ x, f_out x = accF x + dihF x *
        ((if isLin then (gchi0R + x ⟨k, hk⟩ * gchi1R) * negGV else (4 * mm1 / Real.pi) * negGV)
          + (if isZeroAxis then bV else 0))) := by
  set base := acc.length
  have h50 : 50 ≤ base := hinv.hlen
  have get_m : ∀ (f : (Fin 6 → ℝ) → ℝ) (m : List ((Fin 6 → ℝ) → ℝ)),
      OxI.idxGetG (f :: (m ++ acc)) (base + m.length) = some f := fun f m => by
    have heq : base + m.length = (m ++ acc).length := by simp [base]; omega
    rw [heq]; exact idxGetI_cons_top f (m ++ acc)
  unfold dihAccBlock
  -- First compute the weight `wF`
  have hblk : ∃ (wF : (Fin 6 → ℝ) → ℝ) (m1 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I
        (if !isLin then [mk2 4 46 negGIdx]
         else [mk2 4 k 48, mk2 2 47 base, mk2 4 (base + 1) negGIdx]) acc
        = some (wF :: m1 ++ acc) ∧
      (wF :: m1).length = (if !isLin then 1 else 3) ∧
      (∀ x, wF x = if isLin then (gchi0R + x ⟨k, hk⟩ * gchi1R) * negGV else (4 * mm1 / Real.pi) *
        negGV) := by
    cases isLin
    · simp only [Bool.not_false, ↓reduceIte]
      have s0 : evalOxFun6I acc (mk2 4 46 negGIdx) = some (fun _ => (4 * mm1 / Real.pi) * negGV) :=
        by
        dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hinv.h4Mm1Pi, hnegG]; rfl
      exact ⟨_, [], fold_cons_eq s0 rfl, rfl, fun _ => rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set g0 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨k, hk⟩ * gchi1R
      set g1 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R + g0 x
      set g2 : (Fin 6 → ℝ) → ℝ := fun x => g1 x * negGV
      have s0 : evalOxFun6I acc (mk2 4 k 48) = some g0 := by
        dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hinv.hyN k hk, hinv.hGchi1]; rfl
      have s1 : evalOxFun6I (g0 :: acc) (mk2 2 47 base) = some g1 := by
        have ha : OxI.idxGetG (g0 :: acc) 47 = some (fun _ => gchi0R) := by
          rw [idxGetI_cons_old _ _ _ (by omega)]; exact hinv.hGchi0
        have hb0 : OxI.idxGetG (g0 :: acc) base = some g0 := idxGetI_cons_top g0 acc
        dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb0]; rfl
      have s2 : evalOxFun6I ([g1, g0] ++ acc) (mk2 4 (base + 1) negGIdx) = some g2 := by
        have ha : OxI.idxGetG ([g1, g0] ++ acc) (base + 1) = some g1 := get_m g1 [g0]
        have hb0 : OxI.idxGetG ([g1, g0] ++ acc) negGIdx = some (fun _ => negGV) := by
          rw [idxGetI_append [g1, g0] acc _ hnegG_lt]; exact hnegG
        dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb0]; rfl
      exact ⟨g2, [g1, g0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)), rfl, fun _ =>
        rfl⟩
  obtain ⟨wF, m1, hfold1, hlen1, hwF⟩ := hblk
  have hblkLen : (if !isLin then [mk2 4 46 negGIdx]
                  else [mk2 4 k 48, mk2 2 47 base, mk2 4 (base + 1) negGIdx]).length
                = (if !isLin then 1 else 3) := by cases isLin <;> rfl
  simp only [fold_append, hfold1, Option.bind_some, hblkLen]
  have hcur2 : base + (if !isLin then 1 else 3) = (wF :: m1 ++ acc).length := by
    have hlen_app : (wF :: m1 ++ acc).length = (wF :: m1).length + acc.length := by
      simp only [List.cons_append, List.length_cons, List.length_append]; omega
    rw [hlen_app, hlen1]; omega
  have hwIdx : base + (if !isLin then 1 else 3) - 1 = (m1 ++ acc).length := by
    have : (wF :: m1 ++ acc).length = (m1 ++ acc).length + 1 := rfl
    omega
  -- Next: optional `+ B`
  cases isZeroAxis
  · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
    rw [show FoldI evalOxFun6I [] (wF :: m1 ++ acc) = some (wF :: m1 ++ acc) from rfl,
      Option.bind_some]
    set pF : (Fin 6 → ℝ) → ℝ := fun x => dihF x * wF x
    set rF : (Fin 6 → ℝ) → ℝ := fun x => accF x + pF x
    have sp : evalOxFun6I (wF :: m1 ++ acc) (mk2 4 di (base + (if !isLin then 1 else 3) - 1)) = some
      pF := by
      have ha : OxI.idxGetG (wF :: m1 ++ acc) di = some dihF := by
        rw [show wF :: m1 ++ acc = (wF :: m1) ++ acc from rfl, idxGetI_append _ _ _ hdi_lt]; exact
          hdi
      have hb0 : OxI.idxGetG (wF :: m1 ++ acc) (base + (if !isLin then 1 else 3) - 1) = some wF :=
        by
        rw [hwIdx]; exact idxGetI_cons_top wF (m1 ++ acc)
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb0]; rfl
    have sr : evalOxFun6I (pF :: wF :: m1 ++ acc) (mk2 2 accIdx (base + (if !isLin then 1 else 3)))
      = some rF := by
      have ha : OxI.idxGetG (pF :: wF :: m1 ++ acc) accIdx = some accF := by
        rw [show pF :: wF :: m1 ++ acc = (pF :: wF :: m1) ++ acc from rfl, idxGetI_append _ _ _
          hacc_lt]; exact hacc
      have hb0 : OxI.idxGetG (pF :: wF :: m1 ++ acc) (base + (if !isLin then 1 else 3)) = some pF :=
        by
        rw [hcur2]; exact idxGetI_cons_top pF (wF :: m1 ++ acc)
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb0]; rfl
    refine ⟨rF, pF :: wF :: m1, fold_cons_eq sp (fold_cons_eq sr rfl), ?_, fun x => by simp [rF, pF,
      hwF x]⟩
    simp only [List.length_cons, List.length_nil, List.length_append, hblkLen, hlen1]
  · simp only [↓reduceIte, List.length_singleton]
    set w2F : (Fin 6 → ℝ) → ℝ := fun x => wF x + bV
    set pF : (Fin 6 → ℝ) → ℝ := fun x => dihF x * w2F x
    set rF : (Fin 6 → ℝ) → ℝ := fun x => accF x + pF x
    have sw2 : evalOxFun6I (wF :: m1 ++ acc) (mk2 2 (base + (if !isLin then 1 else 3) - 1) bIdx) =
      some w2F := by
      have ha : OxI.idxGetG (wF :: m1 ++ acc) (base + (if !isLin then 1 else 3) - 1) = some wF := by
        rw [hwIdx]; exact idxGetI_cons_top wF (m1 ++ acc)
      have hb0 : OxI.idxGetG (wF :: m1 ++ acc) bIdx = some (fun _ => bV) := by
        rw [show wF :: m1 ++ acc = (wF :: m1) ++ acc from rfl, idxGetI_append _ _ _ hb_lt]; exact hb
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb0]; rfl
    have sp : evalOxFun6I (w2F :: wF :: m1 ++ acc) (mk2 4 di (base + (if !isLin then 1 else 3))) =
      some pF := by
      have ha : OxI.idxGetG (w2F :: wF :: m1 ++ acc) di = some dihF := by
        rw [show w2F :: wF :: m1 ++ acc = (w2F :: wF :: m1) ++ acc from rfl, idxGetI_append _ _ _
          hdi_lt]; exact hdi
      have hb0 : OxI.idxGetG (w2F :: wF :: m1 ++ acc) (base + (if !isLin then 1 else 3)) = some w2F
        := by
        rw [hcur2]; exact idxGetI_cons_top w2F (wF :: m1 ++ acc)
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb0]; rfl
    have sr : evalOxFun6I (pF :: w2F :: wF :: m1 ++ acc) (mk2 2 accIdx (base + (if !isLin then 1
      else 3) + 1)) = some rF := by
      have ha : OxI.idxGetG (pF :: w2F :: wF :: m1 ++ acc) accIdx = some accF := by
        rw [show pF :: w2F :: wF :: m1 ++ acc = (pF :: w2F :: wF :: m1) ++ acc from rfl,
            idxGetI_append _ _ _ hacc_lt]; exact hacc
      have hb0 : OxI.idxGetG (pF :: w2F :: wF :: m1 ++ acc) (base + (if !isLin then 1 else 3) + 1) =
        some pF := by
        rw [show base + (if !isLin then 1 else 3) + 1 = (w2F :: wF :: m1 ++ acc).length from by
              have : (w2F :: wF :: m1 ++ acc).length = (wF :: m1 ++ acc).length + 1 := rfl; omega]
        exact idxGetI_cons_top pF (w2F :: wF :: m1 ++ acc)
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb0]; rfl
    have hstep : Option.bind (FoldI evalOxFun6I [mk2 2 (base + (if !isLin then 1 else 3) - 1) bIdx]
      (wF :: m1 ++ acc))
        (FoldI evalOxFun6I [mk2 4 di (base + (if !isLin then 1 else 3)), mk2 2 accIdx (base + (if
          !isLin then 1 else 3) + 1)])
        = some (rF :: pF :: w2F :: wF :: m1 ++ acc) := by
      rw [fold_cons_eq sw2 rfl, Option.bind_some]
      exact fold_cons_eq sp (fold_cons_eq sr rfl)
    refine ⟨rF, pF :: w2F :: wF :: m1, hstep, ?_, fun x => by simp [rF, pF, w2F, hwF x]⟩
    simp only [List.length_cons, List.length_nil, List.length_append, hblkLen, hlen1]

private theorem fold_bumpNodes (accF : (Fin 6 → ℝ) → ℝ) (acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : PreludeInv acc) (hhead : OxI.idxGetG acc (acc.length - 1) = some accF) :
    ∃ (f_out : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (bumpNodes (acc.length - 1) acc.length) acc = some (f_out :: more ++ acc) ∧
      (f_out :: more).length = 12 ∧
      (∀ x, f_out x = accF x + (bump (x 0 / 2) - bump (x 3 / 2))) := by
  set base := acc.length
  have h50 : 50 ≤ base := hinv.hlen
  have hacc_lt : base - 1 < base := by omega
  have get_m : ∀ (f : (Fin 6 → ℝ) → ℝ) (m : List ((Fin 6 → ℝ) → ℝ)),
      OxI.idxGetG (f :: (m ++ acc)) (base + m.length) = some f := fun f m => by
    have heq : base + m.length = (m ++ acc).length := by simp [base]; omega
    rw [heq]; exact idxGetI_cons_top f (m ++ acc)
  have hqHalf : (qrVal (⟨1, 1⟩ : OxI.QR) : ℝ) = 1 / 2 := by norm_num [qrVal]
  have hqH0 : (qrVal (⟨63, 49⟩ : OxI.QR) : ℝ) = 63 / 50 := by norm_num [qrVal]
  have hqKB : (qrVal (⟨125000, 106928⟩ : OxI.QR) : ℝ) = 125000 / 106929 := by norm_num [qrVal]
  unfold bumpNodes
  set b0 : (Fin 6 → ℝ) → ℝ := fun _ => (1 / 2 : ℝ)
  set b1 : (Fin 6 → ℝ) → ℝ := fun _ => (63 / 50 : ℝ)
  set b2 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * (1 / 2)
  set b3 : (Fin 6 → ℝ) → ℝ := fun x => b2 x - 63 / 50
  set b4 : (Fin 6 → ℝ) → ℝ := fun x => b3 x * b3 x
  set b5 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * (1 / 2)
  set b6 : (Fin 6 → ℝ) → ℝ := fun x => b5 x - 63 / 50
  set b7 : (Fin 6 → ℝ) → ℝ := fun x => b6 x * b6 x
  set b8 : (Fin 6 → ℝ) → ℝ := fun x => b7 x - b4 x
  set b9 : (Fin 6 → ℝ) → ℝ := fun _ => (125000 / 106929 : ℝ)
  set b10 : (Fin 6 → ℝ) → ℝ := fun x => b8 x * (125000 / 106929)
  set b11 : (Fin 6 → ℝ) → ℝ := fun x => accF x + b10 x
  have s0 : evalOxFun6I acc (mkc ⟨1, 1⟩) = some b0 := by simp [evalOxFun6I, evalNodeFunI, mkc,
    hqHalf, b0]
  have s1 : evalOxFun6I (b0 :: acc) (mkc ⟨63, 49⟩) = some b1 := by simp [evalOxFun6I, evalNodeFunI,
    mkc, hqH0, b1]
  have s2 : evalOxFun6I ([b1, b0] ++ acc) (mk2 4 0 base) = some b2 := by
    have ha : OxI.idxGetG ([b1, b0] ++ acc) 0 = some (fun x => x 0) := by
      rw [idxGetI_append _ _ 0 (by omega)]; exact hinv.hyN 0 (by decide)
    have hb : OxI.idxGetG ([b1, b0] ++ acc) base = some b0 := by
      rw [show [b1, b0] ++ acc = b1 :: (b0 :: acc) from rfl,
          idxGetI_cons_old _ _ _ (by simp [base]), idxGetI_cons_top]
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
  have s3 : evalOxFun6I ([b2, b1, b0] ++ acc) (mk2 3 (base + 2) (base + 1)) = some b3 := by
    have ha : OxI.idxGetG ([b2, b1, b0] ++ acc) (base + 2) = some b2 := get_m b2 [b1, b0]
    have hb : OxI.idxGetG ([b2, b1, b0] ++ acc) (base + 1) = some b1 := by
      rw [show [b2, b1, b0] ++ acc = [b2] ++ (b1 :: ([b0] ++ acc)) from rfl,
          idxGetI_append [b2] _ _ (by simp [base])]; exact get_m b1 [b0]
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
  have s4 : evalOxFun6I ([b3, b2, b1, b0] ++ acc) (mk2 4 (base + 3) (base + 3)) = some b4 := by
    have ha : OxI.idxGetG ([b3, b2, b1, b0] ++ acc) (base + 3) = some b3 := get_m b3 [b2, b1, b0]
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha]; rfl
  have s5 : evalOxFun6I ([b4, b3, b2, b1, b0] ++ acc) (mk2 4 3 base) = some b5 := by
    have ha : OxI.idxGetG ([b4, b3, b2, b1, b0] ++ acc) 3 = some (fun x => x 3) := by
      rw [idxGetI_append _ _ 3 (by omega)]; exact hinv.hyN 3 (by decide)
    have hb : OxI.idxGetG ([b4, b3, b2, b1, b0] ++ acc) base = some b0 := by
      rw [show [b4, b3, b2, b1, b0] ++ acc = [b4, b3, b2, b1] ++ (b0 :: acc) from rfl,
          idxGetI_append [b4, b3, b2, b1] _ _ (by simp [base]), idxGetI_cons_top]
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
  have s6 : evalOxFun6I ([b5, b4, b3, b2, b1, b0] ++ acc) (mk2 3 (base + 5) (base + 1)) = some b6 :=
    by
    have ha : OxI.idxGetG ([b5, b4, b3, b2, b1, b0] ++ acc) (base + 5) = some b5 := get_m b5 [b4,
      b3, b2, b1, b0]
    have hb : OxI.idxGetG ([b5, b4, b3, b2, b1, b0] ++ acc) (base + 1) = some b1 := by
      rw [show [b5, b4, b3, b2, b1, b0] ++ acc = [b5, b4, b3, b2] ++ (b1 :: ([b0] ++ acc)) from rfl,
          idxGetI_append [b5, b4, b3, b2] _ _ (by simp [base])]; exact get_m b1 [b0]
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
  have s7 : evalOxFun6I ([b6, b5, b4, b3, b2, b1, b0] ++ acc) (mk2 4 (base + 6) (base + 6)) = some
    b7 := by
    have ha : OxI.idxGetG ([b6, b5, b4, b3, b2, b1, b0] ++ acc) (base + 6) = some b6 := get_m b6
      [b5, b4, b3, b2, b1, b0]
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha]; rfl
  have s8 : evalOxFun6I ([b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (mk2 3 (base + 7) (base + 4)) =
    some b8 := by
    have ha : OxI.idxGetG ([b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (base + 7) = some b7 := get_m b7
      [b6, b5, b4, b3, b2, b1, b0]
    have hb : OxI.idxGetG ([b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (base + 4) = some b4 := by
      rw [show [b7, b6, b5, b4, b3, b2, b1, b0] ++ acc = [b7, b6, b5] ++ (b4 :: ([b3, b2, b1, b0] ++
        acc)) from rfl,
          idxGetI_append [b7, b6, b5] _ _ (by simp [base])]; exact get_m b4 [b3, b2, b1, b0]
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
  have s9 : evalOxFun6I ([b8, b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (mkc ⟨125000, 106928⟩) = some
    b9 := by
    simp [evalOxFun6I, evalNodeFunI, mkc, hqKB, b9]
  have s10 : evalOxFun6I ([b9, b8, b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (mk2 4 (base + 8) (base +
    9)) = some b10 := by
    have ha : OxI.idxGetG ([b9, b8, b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (base + 8) = some b8 :=
      by
      rw [show [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0] ++ acc =
            [b9] ++ (b8 :: ([b7, b6, b5, b4, b3, b2, b1, b0] ++ acc)) from rfl,
          idxGetI_append [b9] _ _ (by simp [base])]; exact get_m b8 [b7, b6, b5, b4, b3, b2, b1, b0]
    have hb : OxI.idxGetG ([b9, b8, b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (base + 9) = some b9 :=
      get_m b9 [b8, b7, b6, b5, b4, b3, b2, b1, b0]
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
  have s11 : evalOxFun6I ([b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (mk2 2 (base - 1)
    (base + 10)) = some b11 := by
    have ha : OxI.idxGetG ([b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (base - 1) = some
      accF := by
      rw [idxGetI_append _ _ _ hacc_lt]; exact hhead
    have hb : OxI.idxGetG ([b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0] ++ acc) (base + 10) = some
      b10 := get_m b10 [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0]
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
  refine ⟨b11, [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0],
    fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7
      (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 (fold_cons_eq s11 rfl))))))))))),
    rfl, fun x => ?_⟩
  simp only [b11, b10, b8, b7, b6, b5, b4, b3, b2, ← bump_diff_eq]

private theorem fold_oxHead (cfg : OxDebtCfg) (acc6 : List ((Fin 6 → ℝ) → ℝ))
    (hinv6 : PreludeInv acc6) :
    let base := acc6.length
    let gR : ℝ := if cfg.gHalf then 1 / 2 else 1
    ∃ (th4 : (Fin 6 → ℝ) → ℝ) (accH : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I [mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩), mk2 4 38 base,
          mkc (if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩), mk2 4 45 (base + 2),
          mk2 2 (base + 1) (base + 3), mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩),
          mkc cfg.cB] acc6 = some accH ∧
      accH.length = base + 7 ∧ PreludeInv accH ∧
      OxI.idxGetG accH (base + 5) = some (fun _ => -gR) ∧
      OxI.idxGetG accH (base + 6) = some (fun _ => (qrVal cfg.cB : ℝ)) ∧
      OxI.idxGetG accH (base + 4) = some th4 ∧
      (∀ x, th4 x = Real.sqrt (deltaXY x) * (gR / 12) + (8 * mm1) * gR) ∧
      ∀ j < base, OxI.idxGetG accH j = OxI.idxGetG acc6 j := by
  intro base gR
  have hVolQ : (qrVal (if cfg.gHalf then (⟨1, 23⟩ : OxI.QR) else ⟨1, 11⟩) : ℝ) = gR / 12 := by
    cases hgh : cfg.gHalf <;> simp [hgh, gR, qrVal] <;> norm_num
  have hGQ : (qrVal (if cfg.gHalf then (⟨1, 1⟩ : OxI.QR) else ⟨1, 0⟩) : ℝ) = gR := by
    (cases hgh : cfg.gHalf <;> simp [hgh, gR, qrVal]); norm_num
  have hNegGQ : (qrVal (if cfg.gHalf then (⟨-1, 1⟩ : OxI.QR) else ⟨-1, 0⟩) : ℝ) = -gR := by
    (cases hgh : cfg.gHalf <;> simp [hgh, gR, qrVal]); norm_num
  set th0 : (Fin 6 → ℝ) → ℝ := fun _ => gR / 12
  set th1 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (deltaXY x) * (gR / 12)
  set th2 : (Fin 6 → ℝ) → ℝ := fun _ => gR
  set th3 : (Fin 6 → ℝ) → ℝ := fun _ => (8 * mm1) * gR
  set th4 : (Fin 6 → ℝ) → ℝ := fun x => th1 x + (8 * mm1) * gR
  set th5 : (Fin 6 → ℝ) → ℝ := fun _ => -gR
  set th6 : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cB : ℝ)
  set tHeadOut : List ((Fin 6 → ℝ) → ℝ) := [th6, th5, th4, th3, th2, th1, th0]
  have htHead : FoldI evalOxFun6I
      [mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩), mk2 4 38 base,
       mkc (if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩), mk2 4 45 (base + 2),
       mk2 2 (base + 1) (base + 3), mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩),
       mkc cfg.cB] acc6 = some (tHeadOut ++ acc6) := by
    have get_m6 : ∀ (f : (Fin 6 → ℝ) → ℝ) (m : List ((Fin 6 → ℝ) → ℝ)),
        OxI.idxGetG (f :: (m ++ acc6)) (base + m.length) = some f := fun f m => by
      have heq : base + m.length = (m ++ acc6).length := by simp [base]; omega
      rw [heq]; exact idxGetI_cons_top f (m ++ acc6)
    have h50 := hinv6.hlen
    have s0 : evalOxFun6I acc6 (mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩)) = some th0 := by
      simp [evalOxFun6I, evalNodeFunI, mkc, hVolQ, th0]
    have s1 : evalOxFun6I (th0 :: acc6) (mk2 4 38 base) = some th1 := by
      have ha : OxI.idxGetG (th0 :: acc6) 38 = some (fun x => Real.sqrt (deltaXY x)) := by
        rw [idxGetI_cons_old _ _ _ (by omega)]; exact hinv6.hsqrtD
      have hb : OxI.idxGetG (th0 :: acc6) base = some th0 := idxGetI_cons_top th0 acc6
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have s2 : evalOxFun6I ([th1, th0] ++ acc6) (mkc (if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩)) = some
      th2 := by
      simp [evalOxFun6I, evalNodeFunI, mkc, hGQ, th2]
    have s3 : evalOxFun6I ([th2, th1, th0] ++ acc6) (mk2 4 45 (base + 2)) = some th3 := by
      have ha : OxI.idxGetG ([th2, th1, th0] ++ acc6) 45 = some (fun _ => 8 * mm1) := by
        rw [idxGetI_append _ _ 45 (by omega)]; exact hinv6.h8Mm1
      have hb : OxI.idxGetG ([th2, th1, th0] ++ acc6) (base + 2) = some th2 := get_m6 th2 [th1, th0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have s4 : evalOxFun6I ([th3, th2, th1, th0] ++ acc6) (mk2 2 (base + 1) (base + 3)) = some th4 :=
      by
      have ha : OxI.idxGetG ([th3, th2, th1, th0] ++ acc6) (base + 1) = some th1 := by
        rw [show [th3, th2, th1, th0] ++ acc6 = [th3, th2] ++ (th1 :: ([th0] ++ acc6)) from rfl,
            idxGetI_append [th3, th2] _ _ (by simp [base])]; exact get_m6 th1 [th0]
      have hb : OxI.idxGetG ([th3, th2, th1, th0] ++ acc6) (base + 3) = some th3 := get_m6 th3 [th2,
        th1, th0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have s5 : evalOxFun6I ([th4, th3, th2, th1, th0] ++ acc6) (mkc (if cfg.gHalf then ⟨-1, 1⟩ else
      ⟨-1, 0⟩)) = some th5 := by
      simp [evalOxFun6I, evalNodeFunI, mkc, hNegGQ, th5]
    have s6 : evalOxFun6I ([th5, th4, th3, th2, th1, th0] ++ acc6) (mkc cfg.cB) = some th6 := by
      simp [evalOxFun6I, evalNodeFunI, mkc, qrVal, th6]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 rfl))))))
  set accH := tHeadOut ++ acc6
  have hinvH : PreludeInv accH := hinv6.append tHeadOut
  have hlenH : accH.length = base + 7 := by simp [accH, tHeadOut, base]
  have get_negG : OxI.idxGetG accH (base + 5) = some (fun _ => -gR) := by
    rw [show accH = [th6] ++ (th5 :: ([th4, th3, th2, th1, th0] ++ acc6)) from rfl,
        idxGetI_append [th6] _ _ (by simp [base])]
    have : base + 5 = ([th4, th3, th2, th1, th0] ++ acc6).length := by simp [base]
    rw [this]; exact idxGetI_cons_top th5 _
  have get_B : OxI.idxGetG accH (base + 6) = some (fun _ => (qrVal cfg.cB : ℝ)) := by
    have : base + 6 = ([th5, th4, th3, th2, th1, th0] ++ acc6).length := by simp [base]
    rw [this]; exact idxGetI_cons_top th6 _
  have get_acc0 : OxI.idxGetG accH (base + 4) = some th4 := by
    rw [show accH = [th6, th5] ++ (th4 :: ([th3, th2, th1, th0] ++ acc6)) from rfl,
        idxGetI_append [th6, th5] _ _ (by simp [base])]
    have : base + 4 = ([th3, th2, th1, th0] ++ acc6).length := by simp [base]
    rw [this]; exact idxGetI_cons_top th4 _
  exact ⟨th4, accH, htHead, hlenH, hinvH, get_negG, get_B, get_acc0, fun _ => rfl,
    fun j hj => idxGetI_append tHeadOut acc6 j hj⟩

private theorem fold_oxBump (cfg : OxDebtCfg)
    (fa5 : (Fin 6 → ℝ) → ℝ) (accA5 : List ((Fin 6 → ℝ) → ℝ))
    (hinvA5 : PreludeInv accA5)
    (get_topA5 : OxI.idxGetG accA5 (accA5.length - 1) = some fa5) :
    ∃ (fb : (Fin 6 → ℝ) → ℝ) (accB : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (if cfg.hasBump then bumpNodes (accA5.length - 1) accA5.length else [])
        accA5
        = some accB ∧
      accB.length = accA5.length + (if cfg.hasBump then bumpNodes (accA5.length - 1) accA5.length
        else []).length ∧
      PreludeInv accB ∧
      OxI.idxGetG accB (accB.length - 1) = some fb ∧
      (∀ x, fb x = fa5 x + (if cfg.hasBump then (1 : ℝ) else 0) * (bump (x 0 / 2) - bump (x 3 / 2)))
      := by
  cases hbm : cfg.hasBump
  · simp only [Bool.false_eq_true, ↓reduceIte, FoldI, List.length_nil, zero_mul, add_zero]
    exact ⟨fa5, accA5, rfl, rfl, hinvA5, get_topA5, fun _ => rfl⟩
  · simp only [↓reduceIte]
    obtain ⟨fb, mb, hfb, hlb, heqb⟩ := fold_bumpNodes fa5 accA5 hinvA5 get_topA5
    refine ⟨fb, (fb :: mb) ++ accA5, hfb, ?_, hinvA5.append (fb :: mb), ?_, fun x => by simp [heqb
      x]⟩
    · have hb12 : (bumpNodes (accA5.length - 1) accA5.length).length = 12 := rfl
      simp only [List.length_append, hlb, hb12]; omega
    · have : ((fb :: mb) ++ accA5).length - 1 = (mb ++ accA5).length := by simp
      rw [this]; exact idxGetI_cons_top fb _

/-- Evaluate the linear correction appended to an accumulated objective. -/
theorem fold_oxLinearTail (cfg : OxDebtCfg)
    (fb : (Fin 6 → ℝ) → ℝ) (accB : List ((Fin 6 → ℝ) → ℝ))
    (hinvB : PreludeInv accB) (get_topB : OxI.idxGetG accB (accB.length - 1) = some fb) :
    let curLin := accB.length
    ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I [mk2 2 1 2, mk2 2 4 5, mk2 2 curLin (curLin + 1), mkc cfg.cA,
          mk2 4 0 (curLin + 3), mkc cfg.cBb, mk2 4 (curLin + 2) (curLin + 5),
          mk2 2 (curLin + 4) (curLin + 6), mkc cfg.cC, mk2 2 (curLin + 7) (curLin + 8),
          mk2 2 (curLin - 1) (curLin + 9)] accB = some (ff :: fs) ∧
      ∀ x, ff x = fb x + ((x 0 * (qrVal cfg.cA : ℝ) +
        ((x 1 + x 2) + (x 4 + x 5)) * (qrVal cfg.cBb : ℝ)) + (qrVal cfg.cC : ℝ)) := by
  intro curLin
  have h50B : 50 ≤ curLin := hinvB.hlen
  have get_mB : ∀ (f : (Fin 6 → ℝ) → ℝ) (m : List ((Fin 6 → ℝ) → ℝ)),
      OxI.idxGetG (f :: (m ++ accB)) (curLin + m.length) = some f := fun f m => by
    have heq : curLin + m.length = (m ++ accB).length := by simp [curLin]; omega
    rw [heq]; exact idxGetI_cons_top f (m ++ accB)
  set l0 : (Fin 6 → ℝ) → ℝ := fun x => x 1 + x 2
  set l1 : (Fin 6 → ℝ) → ℝ := fun x => x 4 + x 5
  set l2 : (Fin 6 → ℝ) → ℝ := fun x => l0 x + l1 x
  set l3 : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cA : ℝ)
  set l4 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * (qrVal cfg.cA : ℝ)
  set l5 : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cBb : ℝ)
  set l6 : (Fin 6 → ℝ) → ℝ := fun x => l2 x * (qrVal cfg.cBb : ℝ)
  set l7 : (Fin 6 → ℝ) → ℝ := fun x => l4 x + l6 x
  set l8 : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cC : ℝ)
  set l9 : (Fin 6 → ℝ) → ℝ := fun x => l7 x + (qrVal cfg.cC : ℝ)
  set l10 : (Fin 6 → ℝ) → ℝ := fun x => fb x + l9 x
  have htLin : FoldI evalOxFun6I
      [mk2 2 1 2, mk2 2 4 5, mk2 2 curLin (curLin + 1), mkc cfg.cA,
       mk2 4 0 (curLin + 3), mkc cfg.cBb, mk2 4 (curLin + 2) (curLin + 5),
       mk2 2 (curLin + 4) (curLin + 6), mkc cfg.cC, mk2 2 (curLin + 7) (curLin + 8),
       mk2 2 (curLin - 1) (curLin + 9)] accB
      = some (l10 :: [l9, l8, l7, l6, l5, l4, l3, l2, l1, l0] ++ accB) := by
    have s0 : evalOxFun6I accB (mk2 2 1 2) = some l0 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hinvB.hyN 1 (by decide), hinvB.hyN 2
        (by decide)]; rfl
    have s1 : evalOxFun6I (l0 :: accB) (mk2 2 4 5) = some l1 := by
      have ha : OxI.idxGetG (l0 :: accB) 4 = some (fun x => x 4) := by
        rw [idxGetI_cons_old _ _ 4 (by omega)]; exact hinvB.hyN 4 (by decide)
      have hb : OxI.idxGetG (l0 :: accB) 5 = some (fun x => x 5) := by
        rw [idxGetI_cons_old _ _ 5 (by omega)]; exact hinvB.hyN 5 (by decide)
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have s2 : evalOxFun6I ([l1, l0] ++ accB) (mk2 2 curLin (curLin + 1)) = some l2 := by
      have ha : OxI.idxGetG ([l1, l0] ++ accB) curLin = some l0 := by
        rw [show [l1, l0] ++ accB = l1 :: (l0 :: accB) from rfl,
            idxGetI_cons_old _ _ _ (by simp [curLin]), idxGetI_cons_top]
      have hb : OxI.idxGetG ([l1, l0] ++ accB) (curLin + 1) = some l1 := get_mB l1 [l0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have s3 : evalOxFun6I ([l2, l1, l0] ++ accB) (mkc cfg.cA) = some l3 := by simp [evalOxFun6I,
      evalNodeFunI, mkc, qrVal, l3]
    have s4 : evalOxFun6I ([l3, l2, l1, l0] ++ accB) (mk2 4 0 (curLin + 3)) = some l4 := by
      have ha : OxI.idxGetG ([l3, l2, l1, l0] ++ accB) 0 = some (fun x => x 0) := by
        rw [idxGetI_append _ _ 0 (by omega)]; exact hinvB.hyN 0 (by decide)
      have hb : OxI.idxGetG ([l3, l2, l1, l0] ++ accB) (curLin + 3) = some l3 := get_mB l3 [l2, l1,
        l0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have s5 : evalOxFun6I ([l4, l3, l2, l1, l0] ++ accB) (mkc cfg.cBb) = some l5 := by simp
      [evalOxFun6I, evalNodeFunI, mkc, qrVal, l5]
    have s6 : evalOxFun6I ([l5, l4, l3, l2, l1, l0] ++ accB) (mk2 4 (curLin + 2) (curLin + 5)) =
      some l6 := by
      have ha : OxI.idxGetG ([l5, l4, l3, l2, l1, l0] ++ accB) (curLin + 2) = some l2 := by
        rw [show [l5, l4, l3, l2, l1, l0] ++ accB = [l5, l4, l3] ++ (l2 :: ([l1, l0] ++ accB)) from
          rfl,
            idxGetI_append [l5, l4, l3] _ _ (by simp [curLin])]; exact get_mB l2 [l1, l0]
      have hb : OxI.idxGetG ([l5, l4, l3, l2, l1, l0] ++ accB) (curLin + 5) = some l5 := get_mB l5
        [l4, l3, l2, l1, l0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have s7 : evalOxFun6I ([l6, l5, l4, l3, l2, l1, l0] ++ accB) (mk2 2 (curLin + 4) (curLin + 6)) =
      some l7 := by
      have ha : OxI.idxGetG ([l6, l5, l4, l3, l2, l1, l0] ++ accB) (curLin + 4) = some l4 := by
        rw [show [l6, l5, l4, l3, l2, l1, l0] ++ accB = [l6, l5] ++ (l4 :: ([l3, l2, l1, l0] ++
          accB)) from rfl,
            idxGetI_append [l6, l5] _ _ (by simp [curLin])]; exact get_mB l4 [l3, l2, l1, l0]
      have hb : OxI.idxGetG ([l6, l5, l4, l3, l2, l1, l0] ++ accB) (curLin + 6) = some l6 := get_mB
        l6 [l5, l4, l3, l2, l1, l0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have s8 : evalOxFun6I ([l7, l6, l5, l4, l3, l2, l1, l0] ++ accB) (mkc cfg.cC) = some l8 := by
      simp [evalOxFun6I, evalNodeFunI, mkc, qrVal, l8]
    have s9 : evalOxFun6I ([l8, l7, l6, l5, l4, l3, l2, l1, l0] ++ accB) (mk2 2 (curLin + 7) (curLin
      + 8)) = some l9 := by
      have ha : OxI.idxGetG ([l8, l7, l6, l5, l4, l3, l2, l1, l0] ++ accB) (curLin + 7) = some l7 :=
        by
        rw [show [l8, l7, l6, l5, l4, l3, l2, l1, l0] ++ accB = [l8] ++ (l7 :: ([l6, l5, l4, l3, l2,
          l1, l0] ++ accB)) from rfl,
            idxGetI_append [l8] _ _ (by simp [curLin])]; exact get_mB l7 [l6, l5, l4, l3, l2, l1,
              l0]
      have hb : OxI.idxGetG ([l8, l7, l6, l5, l4, l3, l2, l1, l0] ++ accB) (curLin + 8) = some l8 :=
        get_mB l8 [l7, l6, l5, l4, l3, l2, l1, l0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    have s10 : evalOxFun6I ([l9, l8, l7, l6, l5, l4, l3, l2, l1, l0] ++ accB) (mk2 2 (curLin - 1)
      (curLin + 9)) = some l10 := by
      have ha : OxI.idxGetG ([l9, l8, l7, l6, l5, l4, l3, l2, l1, l0] ++ accB) (curLin - 1) = some
        fb := by
        rw [idxGetI_append _ _ _ (by omega)]; exact get_topB
      have hb : OxI.idxGetG ([l9, l8, l7, l6, l5, l4, l3, l2, l1, l0] ++ accB) (curLin + 9) = some
        l9 := get_mB l9 [l8, l7, l6, l5, l4, l3, l2, l1, l0]
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]; rfl
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7
      (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 rfl))))))))))
  exact ⟨l10, [l9, l8, l7, l6, l5, l4, l3, l2, l1, l0] ++ accB, htLin, fun _ => rfl⟩

private theorem fold_oxNodeBlocks (cfg : OxDebtCfg) (sig : ℕ) (s0 s1 s2 s3 : OxI.QR)
    (acc0 acc1 acc2 acc3 acc4 acc5 acc6 accH accA0 accA1 accA2 accA3 accA4 accA5 accB :
      List ((Fin 6 → ℝ) → ℝ)) (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ))
    (hfold0 : FoldI evalOxFun6I (preludeNodes s0 s1 s2 s3) [] = some acc0)
    (lb0 : acc0.length = 50)
    (hf0 : FoldI evalOxFun6I (dihNodes 0 (sigBit sig 0) acc0.length) acc0 = some acc1)
    (lb1 : acc1.length = 50 + (dihNodes 0 (sigBit sig 0) 50).length)
    (hf1 : FoldI evalOxFun6I (dihNodes 1 (sigBit sig 1) acc1.length) acc1 = some acc2)
    (lb2 : acc2.length = acc1.length + (dihNodes 1 (sigBit sig 1) acc1.length).length)
    (hf2 : FoldI evalOxFun6I (dihNodes 2 (sigBit sig 2) acc2.length) acc2 = some acc3)
    (lb3 : acc3.length = acc2.length + (dihNodes 2 (sigBit sig 2) acc2.length).length)
    (hf3 : FoldI evalOxFun6I (dihNodes 3 (sigBit sig 3) acc3.length) acc3 = some acc4)
    (lb4 : acc4.length = acc3.length + (dihNodes 3 (sigBit sig 3) acc3.length).length)
    (hf4 : FoldI evalOxFun6I (dihNodes 4 (sigBit sig 4) acc4.length) acc4 = some acc5)
    (lb5 : acc5.length = acc4.length + (dihNodes 4 (sigBit sig 4) acc4.length).length)
    (hf5 : FoldI evalOxFun6I (dihNodes 5 (sigBit sig 5) acc5.length) acc5 = some acc6)
    (lb6 : acc6.length = acc5.length + (dihNodes 5 (sigBit sig 5) acc5.length).length)
    (htHead : let base := acc6.length
      FoldI evalOxFun6I [mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩), mk2 4 38 base,
          mkc (if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩), mk2 4 45 (base + 2),
          mk2 2 (base + 1) (base + 3), mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩),
          mkc cfg.cB] acc6 = some accH)
    (hlenH : accH.length = acc6.length + 7)
    (hfa0 : let base := acc6.length
      FoldI evalOxFun6I (dihAccBlock (cfg.lmMask 0) true 0 (base + 5) (base + 6)
        (base + 4) (acc1.length - 1) accH.length) accH = some accA0)
    (hlenA0 : let base := acc6.length
      accA0.length = base + 7 + (dihAccBlock (cfg.lmMask 0) true 0 (base + 5) (base + 6)
        (base + 4) (acc1.length - 1) (base + 7)).length)
    (hfa1 : let base := acc6.length
      FoldI evalOxFun6I (dihAccBlock (cfg.lmMask 1) false 1 (base + 5) (base + 6)
        (accA0.length - 1) (acc2.length - 1) accA0.length) accA0 = some accA1)
    (hlenA1 : let base := acc6.length
      accA1.length = accA0.length + (dihAccBlock (cfg.lmMask 1) false 1 (base + 5) (base + 6)
        (accA0.length - 1) (acc2.length - 1) (accA0.length)).length)
    (hfa2 : let base := acc6.length
      FoldI evalOxFun6I (dihAccBlock (cfg.lmMask 2) false 2 (base + 5) (base + 6)
        (accA1.length - 1) (acc3.length - 1) accA1.length) accA1 = some accA2)
    (hlenA2 : let base := acc6.length
      accA2.length = accA1.length + (dihAccBlock (cfg.lmMask 2) false 2 (base + 5) (base + 6)
        (accA1.length - 1) (acc3.length - 1) (accA1.length)).length)
    (hfa3 : let base := acc6.length
      FoldI evalOxFun6I (dihAccBlock (cfg.lmMask 3) false 3 (base + 5) (base + 6)
        (accA2.length - 1) (acc4.length - 1) accA2.length) accA2 = some accA3)
    (hlenA3 : let base := acc6.length
      accA3.length = accA2.length + (dihAccBlock (cfg.lmMask 3) false 3 (base + 5) (base + 6)
        (accA2.length - 1) (acc4.length - 1) (accA2.length)).length)
    (hfa4 : let base := acc6.length
      FoldI evalOxFun6I (dihAccBlock (cfg.lmMask 4) false 4 (base + 5) (base + 6)
        (accA3.length - 1) (acc5.length - 1) accA3.length) accA3 = some accA4)
    (hlenA4 : let base := acc6.length
      accA4.length = accA3.length + (dihAccBlock (cfg.lmMask 4) false 4 (base + 5) (base + 6)
        (accA3.length - 1) (acc5.length - 1) (accA3.length)).length)
    (hfa5 : let base := acc6.length
      FoldI evalOxFun6I (dihAccBlock (cfg.lmMask 5) false 5 (base + 5) (base + 6)
        (accA4.length - 1) (acc6.length - 1) accA4.length) accA4 = some accA5)
    (hlenA5 : let base := acc6.length
      accA5.length = accA4.length + (dihAccBlock (cfg.lmMask 5) false 5 (base + 5) (base + 6)
        (accA4.length - 1) (acc6.length - 1) (accA4.length)).length)
    (hfoldB : FoldI evalOxFun6I
      (if cfg.hasBump then bumpNodes (accA5.length - 1) accA5.length else []) accA5 = some accB)
    (hlenB : accB.length = accA5.length +
      (if cfg.hasBump then bumpNodes (accA5.length - 1) accA5.length else []).length)
    (htLin : let curLin := accB.length
      FoldI evalOxFun6I [mk2 2 1 2, mk2 2 4 5, mk2 2 curLin (curLin + 1), mkc cfg.cA,
          mk2 4 0 (curLin + 3), mkc cfg.cBb, mk2 4 (curLin + 2) (curLin + 5),
          mk2 2 (curLin + 4) (curLin + 6), mkc cfg.cC, mk2 2 (curLin + 7) (curLin + 8),
          mk2 2 (curLin - 1) (curLin + 9)] accB = some (ff :: fs)) :
    FoldI evalOxFun6I (mkOxNodes cfg sig s0 s1 s2 s3) [] = some (ff :: fs) := by
  let base := acc6.length
  let curLin := accB.length
  unfold mkOxNodes
  extract_lets n0 b0 d0 idx0 b1 d1 idx1 b2 d2 idx2 b3 d3 idx3 b4 d4 idx4 b5 d5 idx5 base' cVol cG
    cNegG tHead negGIdx bIdx a0 c1 a1 c2 a2 c3 a3 c4 a4 c5 a5 c6 tBump curLin' accBeforeLin tLin
  have hd0 : FoldI evalOxFun6I d0 acc0 = some acc1 := by
    change FoldI evalOxFun6I (dihNodes 0 (sigBit sig 0) 50) acc0 = some acc1
    rw [← lb0]; exact hf0
  have hb1 : b1 = acc1.length := lb1.symm
  have hd1 : FoldI evalOxFun6I d1 acc1 = some acc2 := by
    change FoldI evalOxFun6I (dihNodes 1 (sigBit sig 1) b1) acc1 = some acc2
    rw [hb1]; exact hf1
  have hb2 : b2 = acc2.length := by
    change b1 + (dihNodes 1 (sigBit sig 1) b1).length = acc2.length
    rw [hb1]; exact lb2.symm
  have hd2 : FoldI evalOxFun6I d2 acc2 = some acc3 := by
    change FoldI evalOxFun6I (dihNodes 2 (sigBit sig 2) b2) acc2 = some acc3
    rw [hb2]; exact hf2
  have hb3 : b3 = acc3.length := by
    change b2 + (dihNodes 2 (sigBit sig 2) b2).length = acc3.length
    rw [hb2]; exact lb3.symm
  have hd3 : FoldI evalOxFun6I d3 acc3 = some acc4 := by
    change FoldI evalOxFun6I (dihNodes 3 (sigBit sig 3) b3) acc3 = some acc4
    rw [hb3]; exact hf3
  have hb4 : b4 = acc4.length := by
    change b3 + (dihNodes 3 (sigBit sig 3) b3).length = acc4.length
    rw [hb3]; exact lb4.symm
  have hd4 : FoldI evalOxFun6I d4 acc4 = some acc5 := by
    change FoldI evalOxFun6I (dihNodes 4 (sigBit sig 4) b4) acc4 = some acc5
    rw [hb4]; exact hf4
  have hb5 : b5 = acc5.length := by
    change b4 + (dihNodes 4 (sigBit sig 4) b4).length = acc5.length
    rw [hb4]; exact lb5.symm
  have hd5 : FoldI evalOxFun6I d5 acc5 = some acc6 := by
    change FoldI evalOxFun6I (dihNodes 5 (sigBit sig 5) b5) acc5 = some acc6
    rw [hb5]; exact hf5
  have hbase' : base' = base := by
    change b5 + (dihNodes 5 (sigBit sig 5) b5).length = base
    rw [hb5]; exact lb6.symm
  have htHead' : FoldI evalOxFun6I tHead acc6 = some accH := by
    dsimp only [tHead, cVol, cG, cNegG]; rw [hbase']; exact htHead
  have hidx0 : idx0 = acc1.length - 1 := by change b1 - 1 = _; rw [hb1]
  have hidx1 : idx1 = acc2.length - 1 := by change b2 - 1 = _; rw [hb2]
  have hidx2 : idx2 = acc3.length - 1 := by change b3 - 1 = _; rw [hb3]
  have hidx3 : idx3 = acc4.length - 1 := by change b4 - 1 = _; rw [hb4]
  have hidx4 : idx4 = acc5.length - 1 := by change b5 - 1 = _; rw [hb5]
  have hidx5 : idx5 = acc6.length - 1 := by change base' - 1 = _; rw [hbase']
  have ha0 : FoldI evalOxFun6I a0 accH = some accA0 := by
    dsimp only [a0, negGIdx, bIdx]; rw [hbase', hidx0, ← hlenH]; exact hfa0
  have hc1 : c1 = accA0.length := by
    dsimp only [c1, a0, negGIdx, bIdx]; rw [hbase', hidx0]; exact hlenA0.symm
  have ha1 : FoldI evalOxFun6I a1 accA0 = some accA1 := by
    dsimp only [a1, negGIdx, bIdx]; rw [hbase', hc1, hidx1]; exact hfa1
  have hc2 : c2 = accA1.length := by
    dsimp only [c2, a1, negGIdx, bIdx]; rw [hbase', hc1, hidx1]; exact hlenA1.symm
  have ha2 : FoldI evalOxFun6I a2 accA1 = some accA2 := by
    dsimp only [a2, negGIdx, bIdx]; rw [hbase', hc2, hidx2]; exact hfa2
  have hc3 : c3 = accA2.length := by
    dsimp only [c3, a2, negGIdx, bIdx]; rw [hbase', hc2, hidx2]; exact hlenA2.symm
  have ha3 : FoldI evalOxFun6I a3 accA2 = some accA3 := by
    dsimp only [a3, negGIdx, bIdx]; rw [hbase', hc3, hidx3]; exact hfa3
  have hc4 : c4 = accA3.length := by
    dsimp only [c4, a3, negGIdx, bIdx]; rw [hbase', hc3, hidx3]; exact hlenA3.symm
  have ha4 : FoldI evalOxFun6I a4 accA3 = some accA4 := by
    dsimp only [a4, negGIdx, bIdx]; rw [hbase', hc4, hidx4]; exact hfa4
  have hc5 : c5 = accA4.length := by
    dsimp only [c5, a4, negGIdx, bIdx]; rw [hbase', hc4, hidx4]; exact hlenA4.symm
  have ha5 : FoldI evalOxFun6I a5 accA4 = some accA5 := by
    dsimp only [a5, negGIdx, bIdx]; rw [hbase', hc5, hidx5]; exact hfa5
  have hc6 : c6 = accA5.length := by
    dsimp only [c6, a5, negGIdx, bIdx]; rw [hbase', hc5, hidx5]; exact hlenA5.symm
  have htBump' : FoldI evalOxFun6I tBump accA5 = some accB := by
    dsimp only [tBump]; rw [hc6]; exact hfoldB
  have hcurLin' : curLin' = curLin := by
    dsimp only [curLin', tBump]; rw [hc6]; exact hlenB.symm
  have htLin' : FoldI evalOxFun6I tLin accB =
      some (ff :: fs) := by
    dsimp only [tLin, accBeforeLin]; rw [hcurLin']; exact htLin
  exact fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
    (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
    (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
    (fold_append_chain (fold_append_chain (fold_append_chain hfold0 hd0) hd1) hd2) hd3)
    hd4) hd5) htHead') ha0) ha1) ha2) ha3) ha4) ha5) htBump') htLin'

private theorem idxGetI_append_top (f : (Fin 6 → ℝ) → ℝ)
    (m acc extension : List ((Fin 6 → ℝ) → ℝ)) :
    OxI.idxGetG (extension ++ (f :: m ++ acc)) ((f :: m ++ acc).length - 1) = some f := by
  rw [idxGetI_append _ _ _ (by simp)]
  have hindex : (f :: m ++ acc).length - 1 = (m ++ acc).length := by simp
  rw [hindex]
  exact idxGetI_cons_top f _

private theorem oxNode_weight {cfg : OxDebtCfg} {root : CBox6} (hroot : OxRootCond cfg root)
    (x : Fin 6 → ℝ) (hx : root.mem x) (gR : ℝ) (i : Fin 6) :
      (if cfg.lmMask i then (gchi0R + x i * gchi1R) * (-gR) else (4 * mm1 / Real.pi) * (-gR))
      = (-gR) * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x i / 2)) := by
  have hlm := hroot.lm_ok x hx i
  cases hm : cfg.lmMask i
  · simp only [hm, Bool.false_eq_true, ite_false] at hlm ⊢
    rw [lmfun_eq_zero' (by linarith)]
    ring
  · simp only [hm, ite_true] at hlm ⊢
    have hg := gchi_eq_lin (y := x i) (by linarith)
    rw [← hg]; unfold gchi gchi0R gchi1R; ring

/-- **THE SHARED OX SHAPE BANK THEOREM**: for ANY debt `cfg`, ANY 6-bit dihedral signature `sig`,
and ANY `sqrt(Delta)` bracket `(s0,s1,s2,s3)`, the real-function fold of `mkOxNodes` equals
`oxGenFCfg cfg` pointwise on `root`. Replaces ALL 30 `ShapeG*` + 30 `BridgeG*` per debt! -/
theorem mkOxNodes_eval {cfg : OxDebtCfg} {root : CBox6} (hroot : OxRootCond cfg root)
    (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (mkOxNodes cfg sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, root.mem x → ff x = oxGenFCfg cfg x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_prelude s0 s1 s2 s3
  obtain ⟨fd0, m0, hf0, hl0, heq0⟩ := fold_dihNodes hroot 0 (by omega) (sigBit sig 0) acc0 hinv0
  set acc1 := (fd0 :: m0) ++ acc0
  have hinv1 : PreludeInv acc1 := hinv0.append (fd0 :: m0)
  obtain ⟨fd1, m1, hf1, hl1, heq1⟩ := fold_dihNodes hroot 1 (by omega) (sigBit sig 1) acc1 hinv1
  set acc2 := (fd1 :: m1) ++ acc1
  have hinv2 : PreludeInv acc2 := hinv1.append (fd1 :: m1)
  obtain ⟨fd2, m2, hf2, hl2, heq2⟩ := fold_dihNodes hroot 2 (by omega) (sigBit sig 2) acc2 hinv2
  set acc3 := (fd2 :: m2) ++ acc2
  have hinv3 : PreludeInv acc3 := hinv2.append (fd2 :: m2)
  obtain ⟨fd3, m3, hf3, hl3, heq3⟩ := fold_dihNodes hroot 3 (by omega) (sigBit sig 3) acc3 hinv3
  set acc4 := (fd3 :: m3) ++ acc3
  have hinv4 : PreludeInv acc4 := hinv3.append (fd3 :: m3)
  obtain ⟨fd4, m4, hf4, hl4, heq4⟩ := fold_dihNodes hroot 4 (by omega) (sigBit sig 4) acc4 hinv4
  set acc5 := (fd4 :: m4) ++ acc4
  have hinv5 : PreludeInv acc5 := hinv4.append (fd4 :: m4)
  obtain ⟨fd5, m5, hf5, hl5, heq5⟩ := fold_dihNodes hroot 5 (by omega) (sigBit sig 5) acc5 hinv5
  set acc6 := (fd5 :: m5) ++ acc5
  have hinv6 : PreludeInv acc6 := hinv5.append (fd5 :: m5)
  -- Index arithmetic matching `mkOxNodes`
  have lb0 : acc0.length = 50 := hlen0
  have lb1 : acc1.length = 50 + (dihNodes 0 (sigBit sig 0) 50).length := by
    rw [lb0] at hl0; simp only [acc1, List.length_append, lb0, hl0]; omega
  have lb2 : acc2.length = acc1.length + (dihNodes 1 (sigBit sig 1) acc1.length).length := by
    simp only [acc2, List.length_append, hl1]; omega
  have lb3 : acc3.length = acc2.length + (dihNodes 2 (sigBit sig 2) acc2.length).length := by
    simp only [acc3, List.length_append, hl2]; omega
  have lb4 : acc4.length = acc3.length + (dihNodes 3 (sigBit sig 3) acc3.length).length := by
    simp only [acc4, List.length_append, hl3]; omega
  have lb5 : acc5.length = acc4.length + (dihNodes 4 (sigBit sig 4) acc4.length).length := by
    simp only [acc5, List.length_append, hl4]; omega
  have lb6 : acc6.length = acc5.length + (dihNodes 5 (sigBit sig 5) acc5.length).length := by
    simp only [acc6, List.length_append, hl5]; omega
  have get_d0 : OxI.idxGetG acc6 (acc1.length - 1) = some fd0 := by
    simpa only [acc6, acc5, acc4, acc3, acc2, acc1, List.append_assoc, List.nil_append] using
      idxGetI_append_top fd0 m0 acc0
        ((fd5 :: m5) ++ (fd4 :: m4) ++ (fd3 :: m3) ++ (fd2 :: m2) ++ (fd1 :: m1))
  have get_d1 : OxI.idxGetG acc6 (acc2.length - 1) = some fd1 := by
    simpa only [acc6, acc5, acc4, acc3, acc2, List.append_assoc, List.nil_append] using
      idxGetI_append_top fd1 m1 acc1 ((fd5 :: m5) ++ (fd4 :: m4) ++ (fd3 :: m3) ++ (fd2 :: m2))
  have get_d2 : OxI.idxGetG acc6 (acc3.length - 1) = some fd2 := by
    simpa only [acc6, acc5, acc4, acc3, List.append_assoc, List.nil_append] using
      idxGetI_append_top fd2 m2 acc2 ((fd5 :: m5) ++ (fd4 :: m4) ++ (fd3 :: m3))
  have get_d3 : OxI.idxGetG acc6 (acc4.length - 1) = some fd3 := by
    simpa only [acc6, acc5, acc4, List.append_assoc, List.nil_append] using
      idxGetI_append_top fd3 m3 acc3 ((fd5 :: m5) ++ (fd4 :: m4))
  have get_d4 : OxI.idxGetG acc6 (acc5.length - 1) = some fd4 := by
    simpa only [acc6, acc5, List.append_assoc, List.nil_append] using
      idxGetI_append_top fd4 m4 acc4 ((fd5 :: m5))
  have get_d5 : OxI.idxGetG acc6 (acc6.length - 1) = some fd5 := by
    simpa only [acc6, List.append_assoc, List.nil_append] using
      idxGetI_append_top fd5 m5 acc5 ([])
  -- Evaluate `tHead` (7 nodes) on `acc6`
  set base := acc6.length
  set gR : ℝ := if cfg.gHalf then (1 / 2 : ℝ) else 1
  obtain ⟨th4, accH, htHead, hlenH, hinvH, get_negG, get_B, get_acc0, hth4, hkeep⟩ :=
    fold_oxHead cfg acc6 hinv6
  have hfirst {j : ℕ} (hj : j < base) : OxI.idxGetG accH j = OxI.idxGetG acc6 j := hkeep j hj
  have h1lt : acc1.length - 1 < base := by have := hinv1.hlen; omega
  have h2lt : acc2.length - 1 < base := by have := hinv2.hlen; omega
  have h3lt : acc3.length - 1 < base := by have := hinv3.hlen; omega
  have h4lt : acc4.length - 1 < base := by have := hinv4.hlen; omega
  have h5lt : acc5.length - 1 < base := by have := hinv5.hlen; omega
  have h6lt : acc6.length - 1 < base := by have := hinv6.hlen; omega
  obtain ⟨fa0, ma0, hfa0, hla0, heqa0⟩ :=
    fold_dihAccBlock (cfg.lmMask 0) true 0 (by omega) (base + 5) (base + 6)
      (base + 4) (acc1.length - 1) (-gR) (qrVal cfg.cB : ℝ)
      th4 fd0 accH hinvH
      get_negG get_B get_acc0 ((hfirst h1lt).trans get_d0)
      (by omega) (by omega) (by omega) (by omega)
  set accA0 := (fa0 :: ma0) ++ accH
  have hinvA0 : PreludeInv accA0 := hinvH.append (fa0 :: ma0)
  have get_topA0 : OxI.idxGetG accA0 (accA0.length - 1) = some fa0 := by
    simpa only [accA0, List.nil_append] using idxGetI_append_top fa0 ma0 accH []
  have hlenKeepA0 : accH.length ≤ accA0.length := by
    simp only [accA0, List.length_append]
    omega
  have hkeepA0 (j : ℕ) (hj : j < accH.length) :
      OxI.idxGetG accA0 j = OxI.idxGetG accH j :=
    (idxGetI_append (fa0 :: ma0) accH j (by omega))
  obtain ⟨fa1, ma1, hfa1, hla1, heqa1⟩ :=
    fold_dihAccBlock (cfg.lmMask 1) false 1 (by omega) (base + 5) (base + 6)
      (accA0.length - 1) (acc2.length - 1) (-gR) (qrVal cfg.cB : ℝ)
      fa0 fd1 accA0 hinvA0
      ((hkeepA0 _ (by omega)).trans get_negG) ((hkeepA0 _ (by omega)).trans get_B)
      get_topA0 ((hkeepA0 _ (by omega)).trans ((hfirst h2lt).trans get_d1))
      (by omega) (by omega) (by have := hinvA0.hlen; omega) (by omega)
  set accA1 := (fa1 :: ma1) ++ accA0
  have hinvA1 : PreludeInv accA1 := hinvA0.append (fa1 :: ma1)
  have get_topA1 : OxI.idxGetG accA1 (accA1.length - 1) = some fa1 := by
    simpa only [accA1, List.nil_append] using idxGetI_append_top fa1 ma1 accA0 []
  have hlenKeepA1 : accH.length ≤ accA1.length := by
    simp only [accA1, List.length_append]
    omega
  have hkeepA1 (j : ℕ) (hj : j < accH.length) :
      OxI.idxGetG accA1 j = OxI.idxGetG accH j :=
    (idxGetI_append (fa1 :: ma1) accA0 j (by omega)).trans (hkeepA0 j hj)
  obtain ⟨fa2, ma2, hfa2, hla2, heqa2⟩ :=
    fold_dihAccBlock (cfg.lmMask 2) false 2 (by omega) (base + 5) (base + 6)
      (accA1.length - 1) (acc3.length - 1) (-gR) (qrVal cfg.cB : ℝ)
      fa1 fd2 accA1 hinvA1
      ((hkeepA1 _ (by omega)).trans get_negG) ((hkeepA1 _ (by omega)).trans get_B)
      get_topA1 ((hkeepA1 _ (by omega)).trans ((hfirst h3lt).trans get_d2))
      (by omega) (by omega) (by have := hinvA1.hlen; omega) (by omega)
  set accA2 := (fa2 :: ma2) ++ accA1
  have hinvA2 : PreludeInv accA2 := hinvA1.append (fa2 :: ma2)
  have get_topA2 : OxI.idxGetG accA2 (accA2.length - 1) = some fa2 := by
    simpa only [accA2, List.nil_append] using idxGetI_append_top fa2 ma2 accA1 []
  have hlenKeepA2 : accH.length ≤ accA2.length := by
    simp only [accA2, List.length_append]
    omega
  have hkeepA2 (j : ℕ) (hj : j < accH.length) :
      OxI.idxGetG accA2 j = OxI.idxGetG accH j :=
    (idxGetI_append (fa2 :: ma2) accA1 j (by omega)).trans (hkeepA1 j hj)
  obtain ⟨fa3, ma3, hfa3, hla3, heqa3⟩ :=
    fold_dihAccBlock (cfg.lmMask 3) false 3 (by omega) (base + 5) (base + 6)
      (accA2.length - 1) (acc4.length - 1) (-gR) (qrVal cfg.cB : ℝ)
      fa2 fd3 accA2 hinvA2
      ((hkeepA2 _ (by omega)).trans get_negG) ((hkeepA2 _ (by omega)).trans get_B)
      get_topA2 ((hkeepA2 _ (by omega)).trans ((hfirst h4lt).trans get_d3))
      (by omega) (by omega) (by have := hinvA2.hlen; omega) (by omega)
  set accA3 := (fa3 :: ma3) ++ accA2
  have hinvA3 : PreludeInv accA3 := hinvA2.append (fa3 :: ma3)
  have get_topA3 : OxI.idxGetG accA3 (accA3.length - 1) = some fa3 := by
    simpa only [accA3, List.nil_append] using idxGetI_append_top fa3 ma3 accA2 []
  have hlenKeepA3 : accH.length ≤ accA3.length := by
    simp only [accA3, List.length_append]
    omega
  have hkeepA3 (j : ℕ) (hj : j < accH.length) :
      OxI.idxGetG accA3 j = OxI.idxGetG accH j :=
    (idxGetI_append (fa3 :: ma3) accA2 j (by omega)).trans (hkeepA2 j hj)
  obtain ⟨fa4, ma4, hfa4, hla4, heqa4⟩ :=
    fold_dihAccBlock (cfg.lmMask 4) false 4 (by omega) (base + 5) (base + 6)
      (accA3.length - 1) (acc5.length - 1) (-gR) (qrVal cfg.cB : ℝ)
      fa3 fd4 accA3 hinvA3
      ((hkeepA3 _ (by omega)).trans get_negG) ((hkeepA3 _ (by omega)).trans get_B)
      get_topA3 ((hkeepA3 _ (by omega)).trans ((hfirst h5lt).trans get_d4))
      (by omega) (by omega) (by have := hinvA3.hlen; omega) (by omega)
  set accA4 := (fa4 :: ma4) ++ accA3
  have hinvA4 : PreludeInv accA4 := hinvA3.append (fa4 :: ma4)
  have get_topA4 : OxI.idxGetG accA4 (accA4.length - 1) = some fa4 := by
    simpa only [accA4, List.nil_append] using idxGetI_append_top fa4 ma4 accA3 []
  have hlenKeepA4 : accH.length ≤ accA4.length := by
    simp only [accA4, List.length_append]
    omega
  have hkeepA4 (j : ℕ) (hj : j < accH.length) :
      OxI.idxGetG accA4 j = OxI.idxGetG accH j :=
    (idxGetI_append (fa4 :: ma4) accA3 j (by omega)).trans (hkeepA3 j hj)
  obtain ⟨fa5, ma5, hfa5, hla5, heqa5⟩ :=
    fold_dihAccBlock (cfg.lmMask 5) false 5 (by omega) (base + 5) (base + 6)
      (accA4.length - 1) (acc6.length - 1) (-gR) (qrVal cfg.cB : ℝ)
      fa4 fd5 accA4 hinvA4
      ((hkeepA4 _ (by omega)).trans get_negG) ((hkeepA4 _ (by omega)).trans get_B)
      get_topA4 ((hkeepA4 _ (by omega)).trans ((hfirst h6lt).trans get_d5))
      (by omega) (by omega) (by have := hinvA4.hlen; omega) (by omega)
  set accA5 := (fa5 :: ma5) ++ accA4
  have hinvA5 : PreludeInv accA5 := hinvA4.append (fa5 :: ma5)
  have get_topA5 : OxI.idxGetG accA5 (accA5.length - 1) = some fa5 := by
    simpa only [accA5, List.nil_append] using idxGetI_append_top fa5 ma5 accA4 []
  obtain ⟨fb, accB, hfoldB, hlenB, hinvB, get_topB, heqb⟩ :=
    fold_oxBump cfg fa5 accA5 hinvA5 get_topA5
  -- Evaluate `tLin` (11 nodes) on `accB`
  obtain ⟨ff, fs, htLin, hff⟩ := fold_oxLinearTail cfg fb accB hinvB get_topB
  -- Stitch the whole `mkOxNodes` fold together using `fold_append`!
  have hlenA0 : accA0.length = base + 7 + (dihAccBlock (cfg.lmMask 0) true 0 (base + 5) (base + 6)
    (base + 4) (acc1.length - 1) (base + 7)).length := by
    calc
      accA0.length = (fa0 :: ma0).length + accH.length := List.length_append
      _ = _ := by
        change accH.length = base + 7 at hlenH
        rw [hla0, hlenH, Nat.add_comm]
  have hlenA1 : accA1.length = accA0.length + (dihAccBlock (cfg.lmMask 1) false 1 (base + 5) (base +
    6) (accA0.length - 1) (acc2.length - 1) accA0.length).length := by
    simp only [accA1, List.length_append, hla1]; omega
  have hlenA2 : accA2.length = accA1.length + (dihAccBlock (cfg.lmMask 2) false 2 (base + 5) (base +
    6) (accA1.length - 1) (acc3.length - 1) accA1.length).length := by
    simp only [accA2, List.length_append, hla2]; omega
  have hlenA3 : accA3.length = accA2.length + (dihAccBlock (cfg.lmMask 3) false 3 (base + 5) (base +
    6) (accA2.length - 1) (acc4.length - 1) accA2.length).length := by
    simp only [accA3, List.length_append, hla3]; omega
  have hlenA4 : accA4.length = accA3.length + (dihAccBlock (cfg.lmMask 4) false 4 (base + 5) (base +
    6) (accA3.length - 1) (acc5.length - 1) accA3.length).length := by
    simp only [accA4, List.length_append, hla4]; omega
  have hlenA5 : accA5.length = accA4.length + (dihAccBlock (cfg.lmMask 5) false 5 (base + 5) (base +
    6) (accA4.length - 1) (acc6.length - 1) accA4.length).length := by
    simp only [accA5, List.length_append, hla5]; omega
  have hfoldAll := fold_oxNodeBlocks cfg sig s0 s1 s2 s3 acc0 acc1 acc2 acc3 acc4 acc5 acc6 accH
    accA0 accA1 accA2 accA3 accA4 accA5 accB ff fs hfold0 lb0 hf0 lb1 hf1 lb2 hf2 lb3 hf3 lb4
    hf4 lb5 hf5 lb6 htHead hlenH hfa0 hlenA0 hfa1 hlenA1 hfa2 hlenA2 hfa3 hlenA3
    hfa4 hlenA4 hfa5 hlenA5 hfoldB hlenB htLin
  -- Pointwise algebraic closure via `vol4f_eq` + `gchi_eq_lin` + `lmfun_eq_zero'`!
  refine ⟨ff, fs, hfoldAll, ?_⟩
  intro x hx
  have hwt := oxNode_weight hroot x hx gR
  simp only [hff x, heqb x, heqa5 x, heqa4 x, heqa3 x, heqa2 x, heqa1 x,
    heqa0 x,
             hth4 x, heq0 x hx, heq1 x hx, heq2 x hx, heq3 x hx, heq4 x hx, heq5 x hx,
             fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5]
  rw [hwt 0, hwt 1, hwt 2, hwt 3, hwt 4, hwt 5]
  unfold oxGenFCfg oxGenF gamma4fgcy volY volXf dihYPerm deltaXY qrVal
  rw [vol4f_eq]
  simp only [gR, ite_true, Bool.false_eq_true, ite_false]
  ring

/-! ## 6. Vocabulary, batch leaf soundness, compact tree soundness, & master theorem -/

theorem mkOxNodes_vocab (cfg : OxDebtCfg) (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkOxNodes cfg sig s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  have hd : ∀ k sh b, ∀ nd ∈ dihNodes k sh b, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro k sh b nd hnd
    unfold dihNodes at hnd
    cases sh <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd <;>
      rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [mk2, mkc, mks, mk7]; decide)
  have ha : ∀ il iz k n b a d c, ∀ nd ∈ dihAccBlock il iz k n b a d c, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro il iz k n b a d c nd hnd
    unfold dihAccBlock at hnd
    cases il <;> cases iz <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd <;>
      rcases hnd with rfl | rfl | rfl | rfl | rfl |
      rfl <;> (dsimp only [mk2, mkc, mks, mk7]; decide)
  have hb : ∀ a b, ∀ nd ∈ bumpNodes a b, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro a b nd hnd
    unfold bumpNodes at hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [mk2, mkc, mks, mk7]; decide)
  intro nd hnd
  unfold mkOxNodes at hnd
  extract_lets n0 b0 d0 idx0 b1 d1 idx1 b2 d2 idx2 b3 d3 idx3 b4 d4 idx4 b5 d5 idx5 base'
    cVol cG cNegG tHead negGIdx bIdx a0 c1 a1 c2 a2 c3 a3 c4 a4 c5 a5 c6 tBump curLin'
    accBeforeLin tLin at hnd
  simp only [List.mem_append] at hnd
  rcases hnd with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    | h) | h)
  · dsimp only [n0] at h; unfold preludeNodes at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [mk2, mkc, mks, mk7]; decide)
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · dsimp only [tHead] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [mk2, mkc, mks, mk7]; decide)
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · dsimp only [tBump] at h
    cases hbm : cfg.hasBump
    · simp only [hbm, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h
    · simp only [hbm, ↓reduceIte] at h
      exact hb _ _ nd h
  · dsimp only [tLin] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [mk2, mkc, mks, mk7]; decide)

theorem checkCompactLeaf_sound {cfg : OxDebtCfg} {root : CBox6} (hroot : OxRootCond cfg root)
    {lf : CompactLeaf} (hchk : checkCompactLeaf cfg root lf = true) :
    ∀ x, (CBox6.mk lf.lo lf.hi).mem x → 0 < oxGenFCfg cfg x := by
  unfold checkCompactLeaf at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hpack⟩ := hchk
  obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxNodes_eval hroot lf.sig lf.s0 lf.s1 lf.s2 lf.s3
  have hpos := pCheckFuseSymK2S_pos_leaf
    (lf := lf) (cert := mkOxCert cfg lf) hval (fun _ => rfl)
    (mkOxNodes_vocab cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3) hfoldF hpack
  intro x hx
  have hxr : root.mem x := boxSubB_mem_cbox hsub hx
  rw [← heqF x hxr]
  exact hpos x hx

theorem checkLeafBatch_sound {cfg : OxDebtCfg} {root : CBox6} (hroot : OxRootCond cfg root)
    {leaves : List CompactLeaf} (hbatch : checkLeafBatch cfg root leaves = true) :
    ∀ lf ∈ leaves, ∀ x, (CBox6.mk lf.lo lf.hi).mem x → 0 < oxGenFCfg cfg x := by
  intro lf hmem
  exact checkCompactLeaf_sound hroot (List.all_eq_true.mp hbatch lf hmem)

private theorem oxGenFCfg_perm (cfg : OxDebtCfg) (p : Fin 3) (x : Fin 6 → ℝ) :
    oxGenFCfg cfg (fun i => x (oxIdxOf p i)) = oxGenFCfg cfg x := by
  unfold oxGenFCfg
  match p with
  | ⟨0, hi⟩ =>
    have h : (fun i => x (oxIdxOf ⟨0, hi⟩ i)) = oxPerm1 x := by
      change (fun i => x (cOxIdx1 i)) = oxPerm1 x
      rw [cOxIdx1_eq]
      exact (oxPerm1_eq x).symm
    rw [h]
    exact oxGenF_perm1 _ _ _ _ _ _ x
  | ⟨1, hi⟩ =>
    have h : (fun i => x (oxIdxOf ⟨1, hi⟩ i)) = oxPerm2 x := by
      change (fun i => x (cOxIdx2 i)) = oxPerm2 x
      rw [cOxIdx2_eq]
      exact (oxPerm2_eq x).symm
    rw [h]
    exact oxGenF_perm2 _ _ _ _ _ _ x
  | ⟨2, hi⟩ =>
    have h : (fun i => x (oxIdxOf ⟨2, hi⟩ i)) = oxPerm3 x := by
      change (fun i => x (cOxIdx3 i)) = oxPerm3 x
      rw [cOxIdx3_eq]
      exact (oxPerm3_eq x).symm
    rw [h]
    exact oxGenF_perm3 _ _ _ _ _ _ x

theorem checkCompactTree_sound {cfg : OxDebtCfg} (certBoxes : Array CBox6)
    (hcert : ∀ idx (h : idx < certBoxes.size), ∀ x, (certBoxes[idx]).mem x → 0 < oxGenFCfg cfg x) :
    ∀ (t : CompactTree) (cur : CBox6),
      checkCompactTree certBoxes cur t = true →
      ∀ x, cur.mem x → 0 < oxGenFCfg cfg x
  | .cert idx, cur, hchk, x, hx => by
      simp only [checkCompactTree] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by
          cases Decidable.em (idx < certBoxes.size) with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
        have hcb : certBoxes[idx] = cb := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← hcb] at hchk
        exact hcert idx hlt x (boxSubB_mem_cbox hchk hx)
  | .mirror p idx, cur, hchk, x, hx => by
      simp only [checkCompactTree] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by
          cases Decidable.em (idx < certBoxes.size) with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
        have hcb : certBoxes[idx] = cb := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← hcb] at hchk
        exact ox_perm_subbox_pos_cbox (oxIdxOf p) (oxGenFCfg_perm cfg p) hchk (hcert idx hlt) x hx
  | .node d c l r, cur, hchk, x, hx => by
      simp only [checkCompactTree, Bool.and_eq_true] at hchk
      rcases le_total (x d) (qrVal c : ℝ) with hle | hge
      · refine checkCompactTree_sound certBoxes hcert l (boxSplitLeft cur d c) hchk.1 x (fun i =>
        ?_)
        by_cases hid : i = d
        · subst hid
          change (qrVal (cur.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrVal (if i = i then c else cur.hi i) : ℝ)
          simpa only [eq_self, ite_true] using And.intro (hx i).1 hle
        · simpa only [boxSplitLeft, ite_eq_right hid] using hx i
      · refine checkCompactTree_sound certBoxes hcert r (boxSplitRight cur d c) hchk.2 x (fun i =>
        ?_)
        by_cases hid : i = d
        · subst hid
          change (qrVal (if i = i then c else cur.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrVal (cur.hi i) : ℝ)
          simpa only [eq_self, ite_true] using And.intro hge (hx i).2
        · simpa only [boxSplitRight, ite_eq_right hid] using hx i

/-- **MASTER ONE-SHOT OX DEBT CLOSURE THEOREM**:
Given `checkOxRootB = true`, all leaf batches verified (`checkLeafBatch = true`),
and `checkCompactTree = true`, proves `∀ x, root.mem x → 0 < oxGenFCfg cfg x`. -/
theorem oxDebt_pos_of_compact (cfg : OxDebtCfg) (root : CBox6)
    (batches : List (List CompactLeaf)) (tree : CompactTree)
    (hrootB : checkOxRootB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkLeafBatch cfg root b = true)
    (htree : checkCompactTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root
      tree = true) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x := by
  have hroot := oxRootCond_of_checkOxRootB cfg root hrootB
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo
    lf.hi).toArray).size),
      ∀ x, (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx]).mem x → 0 <
        oxGenFCfg cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by
      simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkLeafBatch_sound hroot (hbatches b hb_mem) lf hlf_b x hx
  exact checkCompactTree_sound _ hcert tree root htree

end Kepler.Nli.Engines.OxCompact
