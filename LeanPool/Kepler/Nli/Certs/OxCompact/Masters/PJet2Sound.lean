/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.PJet2Core
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Bern2DSound
public import LeanPool.Kepler.Nli.Engines.OxCompact.ShapeBank

/-!
# PJet2Sound

Kepler.Nli.OxCompact.Masters.PJet2Sound — Soundness & 2D Terminal Theorem for `PJet2Core`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.OxCompact.PJet96


/-! ## 1. Direct `n = 2` `2^-96` SymK2 Positivity via `PJet96Sound` -/

/-- Direct 2D real-function evaluator (`OxI.NNode 2`, zero `tNNode`). -/
noncomputable def evalOxFun2I (prev : List ((Fin 2 → ℝ) → ℝ)) (nd : OxI.NNode 2) :
    Option ((Fin 2 → ℝ) → ℝ) :=
  evalNodeFunI oxLit7R prev nd

theorem lit7Sound_oxLit7P2 : Lit7Sound oxLit7P2 oxLit7R := by
  intro nd R _ hR
  unfold oxLit7P2 at hR
  have h0g : ∀ (v : OxI.PQI) (i : Fin 2), pqiMem ((pCst2 v).g i) 0 := fun _ _ => pqiMem_zero
  have h0e : ∀ (v : OxI.PQI) (i j : Fin 2), pqiMem ((pCst2 v).eL i j) 0 := fun _ _ _ => by
    unfold OxI.PJet.eL pCst2; split_ifs <;> exact pqiMem_zero
  match h : nd.a with
  | 0 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨Real.pi / 2, rfl, pqiMem_pPi2, h0g _, h0e _⟩
  | 1 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨Real.pi / 4, rfl, pqiMem_pPi4, h0g _, h0e _⟩
  | 2 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨8 * mm1, rfl, pqiMem_p8Mm1, h0g _, h0e _⟩
  | 3 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨4 * mm1 / Real.pi, rfl, pqiMem_p4Mm1Pi, h0g _, h0e _⟩
  | 4 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨gchi0R, rfl, pqiMem_pGchi0, h0g _, h0e _⟩
  | 5 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨gchi1R, rfl, pqiMem_pGchi1, h0g _, h0e _⟩
  | _ + 6 => simp only [h, reduceCtorEq] at hR

theorem pCheckFuseSymK2S_pos_2D {lo hi : Fin 2 → OxI.QR} {cert : OxI.NLICert 2}
    {wp : Fin 2 → OxI.PInt} {ff : (Fin 2 → ℝ) → ℝ} {fs : List ((Fin 2 → ℝ) → ℝ)}
    (hle : ∀ i : Fin 2, qrVal (lo i) ≤ qrVal (hi i))
    (hcq : ∀ i : Fin 2, cert.cq i = qrMid (lo i) (hi i))
    (hwp : ∀ i : Fin 2, (qrVal (qrRad (lo i) (hi i)) : ℝ) ≤ pintR (wp i))
    (hvocab : ∀ nd ∈ cert.nodes, nd.op ≤ 7 ∨ nd.op = 11)
    (hfoldF : FoldI evalOxFun2I cert.nodes [] = some (ff :: fs))
    (hcheck : SymK2.pCheckFuseSymK2S oxLit7P2 wp cert = true) :
    ∀ x : Fin 2 → ℝ, (∀ i : Fin 2, (qrVal (lo i) : ℝ) ≤ x i ∧ x i ≤ (qrVal (hi i) : ℝ)) → 0 < ff x
      := by
  have hw0 : ∀ i : Fin 2, 0 ≤ (qrVal (qrRad (lo i) (hi i)) : ℝ) := fun i => by
    rw [qrRad_val]; push_cast
    have hR : (qrVal (lo i) : ℝ) ≤ (qrVal (hi i) : ℝ) := by exact_mod_cast hle i
    linarith
  have hpos := pCheckFuseSymK2S_pos_gen
    (c := fun i => (qrVal (qrMid (lo i) (hi i)) : ℝ)) (wR := fun i => (qrVal (qrRad (lo i) (hi i)) :
      ℝ)) (wp := wp)
    hw0 hwp lit7Sound_oxLit7P2 (fun i => by simp only [hcq i])
    (fun nd hnd => isOxTag_of_le7_or_11 (hvocab nd hnd)) hfoldF hcheck
  intro x hx
  refine hpos x fun i => ?_
  have hxi := hx i
  dsimp only; rw [qrMid_val, qrRad_val]; push_cast; rw [abs_le]; constructor <;> linarith

/-! ## 2. Embedding `Fin 2 → ℝ` into `Fin 6 → ℝ` & `mkOxCorner2DNodes_eval` -/

/-- Insert the two varying lengths into the six-edge vector of a fixed wing configuration. -/
noncomputable def embedY (cfg : Poly2DCfg) (x : Fin 2 → ℝ) : Fin 6 → ℝ :=
  vec6 (x 0) (qrVal cfg.w2 : ℝ) (qrVal cfg.w3 : ℝ) (x 1) (qrVal cfg.w5 : ℝ) (qrVal cfg.w6 : ℝ)

/-- Coordinatewise membership in a two-dimensional rational box. -/
def box2Mem (b : CBox2) (x : Fin 2 → ℝ) : Prop :=
  ∀ i : Fin 2, (qrVal (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrVal (b.hi i) : ℝ)

theorem embedY_mem_box6 {cfg : Poly2DCfg} {b : CBox2} {x : Fin 2 → ℝ} (hx : box2Mem b x) :
    (embedCornerBox6 cfg b).mem (embedY cfg x) := fun i => by
  fin_cases i
  · exact hx 0
  · simp [embedCornerBox6, embedY, vec6]
  · simp [embedCornerBox6, embedY, vec6]
  · exact hx 1
  · simp [embedCornerBox6, embedY, vec6]
  · simp [embedCornerBox6, embedY, vec6]

private noncomputable def pullY (cfg : Poly2DCfg) (f : (Fin 6 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x => f (embedY cfg x)

private def castNoVar6To2 (nd : OxI.NNode 6) : OxI.NNode 2 :=
  ⟨nd.op, nd.a, nd.b, nd.p0, nd.p1, nd.p2, nd.p3, nd.n0, nd.n1, OxI.dZeroJet 2⟩

private theorem evalOxFun2I_cast (cfg : Poly2DCfg) (acc6 : List ((Fin 6 → ℝ) → ℝ))
    (nd : OxI.NNode 6) (hno1 : nd.op ≠ 1) :
    evalOxFun2I (acc6.map (pullY cfg)) (castNoVar6To2 nd) =
      (evalOxFun6I acc6 nd).map (pullY cfg) := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  simp only at hno1
  unfold evalOxFun2I evalOxFun6I evalNodeFunI oxLit7R castNoVar6To2
  match op with
  | 0 => rfl
  | 1 => exact absurd rfl hno1
  | 2 | 3 | 4 =>
    rw [idxGetI_map, idxGetI_map]
    cases OxI.idxGetG acc6 a <;> cases OxI.idxGetG acc6 b <;> rfl
  | 5 | 6 | 11 => rw [idxGetI_map]; cases OxI.idxGetG acc6 a <;> rfl
  | 7 => match a with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  | 8 | 9 | 10 | _ + 12 => rfl

private theorem fold_castNoVar (cfg : Poly2DCfg) :
    ∀ (nodes : List (OxI.NNode 6)) (acc6 : List ((Fin 6 → ℝ) → ℝ)),
      (∀ nd ∈ nodes, nd.op ≠ 1) →
      FoldI evalOxFun2I (nodes.map castNoVar6To2) (acc6.map (pullY cfg)) =
        (FoldI evalOxFun6I nodes acc6).map (List.map (pullY cfg))
  | [], _, _ => rfl
  | nd :: rest, acc6, hno1 => by
      simp only [List.map_cons, FoldI]
      rw [evalOxFun2I_cast cfg acc6 nd (hno1 nd (by simp))]
      cases evalOxFun6I acc6 nd with
      | none => rfl
      | some f =>
        simp only [Option.map_some]
        simpa only [List.map_cons] using fold_castNoVar cfg rest (f :: acc6) fun m hm => hno1 m
          (List.mem_cons_of_mem nd hm)

private theorem opaque_fn2 (f : (Fin 2 → ℝ) → ℝ) : ∃ g : (Fin 2 → ℝ) → ℝ, g = f := ⟨f, rfl⟩
private def checkNodeNo1 {n : Nat} : List (OxI.NNode n) → Bool
  | [] => true
  | nd :: rest => (nd.op != 1) && checkNodeNo1 rest

private theorem checkNodeNo1_sound {n : Nat} : ∀ (l : List (OxI.NNode n)),
    checkNodeNo1 l = true → ∀ nd ∈ l, nd.op ≠ 1
  | [], _, _, h => by cases h
  | x :: xs, h, nd, hmem => by
      simp only [checkNodeNo1, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact h.1
      · exact checkNodeNo1_sound xs h.2 nd hmem'

private def checkNodeVocab {n : Nat} : List (OxI.NNode n) → Bool
  | [] => true
  | nd :: rest => (nd.op ≤ 7 || nd.op == 11) && checkNodeVocab rest

private theorem checkNodeVocab_sound {n : Nat} : ∀ (l : List (OxI.NNode n)),
    checkNodeVocab l = true → ∀ nd ∈ l, nd.op ≤ 7 ∨ nd.op = 11
  | [], _, _, h => by cases h
  | x :: xs, h, nd, hmem => by
      simp only [checkNodeVocab, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact h.1
      · exact checkNodeVocab_sound xs h.2 nd hmem'

private theorem idxGet_new_base {β : Type} (l acc : List β) {k : Nat} (hk : k < l.length) :
    OxI.idxGetG (l ++ acc) (acc.length + k) = OxI.nthOptG l (l.length - 1 - k) := by
  unfold OxI.idxGetG
  rw [show (l ++ acc).length - 1 - (acc.length + k) = l.length - 1 - k by simp; omega]
  have hnth : ∀ (xs : List β) (m : Nat), m < xs.length → OxI.nthOptG (xs ++ acc) m = OxI.nthOptG xs
    m := by
    intro xs; induction xs with
    | nil => intro m hm; simp at hm
    | cons _ _ ih =>
      intro m hm
      cases m with
      | zero => rfl
      | succ m' =>
        apply ih m'
        simp only [List.length_cons] at hm
        omega
  exact hnth l (l.length - 1 - k) (by omega)

private theorem ox_old {β : Type} {m acc : List β} {base k : Nat} {v : β}
    (hb : acc.length = base) (hk : k < base) (hv : OxI.idxGetG acc k = some v) :
    OxI.idxGetG (m ++ acc) k = some v := by
  rw [idxGetI_append m acc k (hb.symm ▸ hk), hv]

private theorem ox_new {β : Type} {m acc : List β} {base j : Nat} {v : β}
    (hb : acc.length = base)
    (hj : j < m.length := by simp only [List.length_cons, List.length_nil]; omega)
    (hv : OxI.nthOptG m (m.length - 1 - j) = some v := by rfl) :
    OxI.idxGetG (m ++ acc) (base + j) = some v := by
  rw [← hb, idxGet_new_base m acc hj, hv]

private theorem ox_new0 {β : Type} {m acc : List β} {base : Nat} {v : β}
    (hb : acc.length = base)
    (hj : 0 < m.length := by simp only [List.length_cons, List.length_nil]; omega)
    (hv : OxI.nthOptG m (m.length - 1) = some v := by rfl) :
    OxI.idxGetG (m ++ acc) base = some v := by
  simpa using ox_new hb hj (by simpa using hv)

private theorem ox2_c {q : OxI.QR} {ns : List (OxI.NNode 2)}
    {m acc res : List ((Fin 2 → ℝ) → ℝ)} {v : (Fin 2 → ℝ) → ℝ}
    (hv : v = fun _ => (qrVal q : ℝ))
    (hrest : FoldI evalOxFun2I ns ((v :: m) ++ acc) = some res) :
    FoldI evalOxFun2I (mkc_2 q :: ns) (m ++ acc) = some res :=
  fold_cons_eq (by rw [hv]; rfl) hrest

private theorem ox2_sub {a b : Nat} {ns : List (OxI.NNode 2)}
    {m acc res : List ((Fin 2 → ℝ) → ℝ)} {fa fb v : (Fin 2 → ℝ) → ℝ}
    (ha : OxI.idxGetG (m ++ acc) a = some fa) (hb : OxI.idxGetG (m ++ acc) b = some fb)
    (hv : v = fun x => fa x - fb x)
    (hrest : FoldI evalOxFun2I ns ((v :: m) ++ acc) = some res) :
    FoldI evalOxFun2I (mk2_2 3 a b :: ns) (m ++ acc) = some res :=
  fold_cons_eq (by simp only [evalOxFun2I, evalNodeFunI, mk2_2, ha, hb, hv]) hrest

private theorem ox2_mul {a b : Nat} {ns : List (OxI.NNode 2)}
    {m acc res : List ((Fin 2 → ℝ) → ℝ)} {fa fb v : (Fin 2 → ℝ) → ℝ}
    (ha : OxI.idxGetG (m ++ acc) a = some fa) (hb : OxI.idxGetG (m ++ acc) b = some fb)
    (hv : v = fun x => fa x * fb x)
    (hrest : FoldI evalOxFun2I ns ((v :: m) ++ acc) = some res) :
    FoldI evalOxFun2I (mk2_2 4 a b :: ns) (m ++ acc) = some res :=
  fold_cons_eq (by simp only [evalOxFun2I, evalNodeFunI, mk2_2, ha, hb, hv]) hrest

private theorem fold_prelude2D_eq (cfg : Poly2DCfg) (s0 s1 s2 s3 : OxI.QR) :
    ∃ acc0 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalOxFun6I (preludeNodes s0 s1 s2 s3) [] = some acc0 ∧
      FoldI evalOxFun2I (prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3) [] =
        some (acc0.map (pullY cfg)) ∧
      acc0.length = 50 ∧ PreludeInv acc0 := by
  obtain ⟨acc0, hf0, hl0, hp0⟩ := fold_prelude s0 s1 s2 s3
  let head6_6 : List (OxI.NNode 6) := [mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1
    5 0]
  let head6_2 : List (OxI.NNode 2) := [mk2_2 1 0 0, mkc_2 cfg.w2, mkc_2 cfg.w3, mk2_2 1 1 0, mkc_2
    cfg.w5, mkc_2 cfg.w6]
  let tail44 : List (OxI.NNode 6) := (preludeNodes s0 s1 s2 s3).drop 6
  have hno1 : ∀ nd ∈ tail44, nd.op ≠ 1 := checkNodeNo1_sound tail44 rfl
  have hf_h6 : FoldI evalOxFun6I head6_6 [] =
      some [fun x : Fin 6 → ℝ => x 5, fun x => x 4, fun x => x 3, fun x => x 2, fun x => x 1, fun x
        => x 0] := rfl
  have hf_h2 : FoldI evalOxFun2I head6_2 [] =
      some ([fun x : Fin 6 → ℝ => x 5, fun x => x 4, fun x => x 3, fun x => x 2, fun x => x 1, fun x
        => x 0].map (pullY cfg)) := rfl
  have hf0' := hf0
  rw [show preludeNodes s0 s1 s2 s3 = head6_6 ++ tail44 from rfl, fold_append, hf_h6,
    Option.bind_some] at hf0'
  refine ⟨acc0, hf0, ?_, hl0, hp0⟩
  rw [show prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3 = head6_2 ++ tail44.map
    castNoVar6To2 from rfl,
      fold_append, hf_h2, Option.bind_some, fold_castNoVar cfg tail44 _ hno1, hf0']; rfl

private theorem dih2DNodes_eq_map (k : Nat) (shifted : Bool) (base : Nat) :
    dih2DNodes k shifted base = (dihNodes k shifted base).map castNoVar6To2 := by
  unfold dih2DNodes dihNodes; cases shifted <;> rfl

private theorem dihAcc2DBlock_eq_map (isLin isZeroAxis : Bool) (k negGIdx bIdx accIdx di curBase :
  Nat) :
    dihAcc2DBlock isLin isZeroAxis k negGIdx bIdx accIdx di curBase =
      (dihAccBlock isLin isZeroAxis k negGIdx bIdx accIdx di curBase).map castNoVar6To2 := by
  unfold dihAcc2DBlock dihAccBlock; cases isLin <;> cases isZeroAxis <;> rfl

private theorem fold_polyTermNodes (c : OxI.QR) (monIdx accIdx : Nat)
    (monF accF : (Fin 2 → ℝ) → ℝ) (acc : List ((Fin 2 → ℝ) → ℝ))
    (hmon : OxI.idxGetG acc monIdx = some monF) (hacc : OxI.idxGetG acc accIdx = some accF)
    (hlt_m : monIdx < acc.length) (hlt_a : accIdx < acc.length) :
    let res := polyTermNodes c monIdx accIdx acc.length
    ∃ (more : List ((Fin 2 → ℝ) → ℝ)) (f_out : (Fin 2 → ℝ) → ℝ),
      FoldI evalOxFun2I res.1 acc = some (more ++ acc) ∧
      more.length = res.1.length ∧
      res.2 < (more ++ acc).length ∧
      OxI.idxGetG (more ++ acc) res.2 = some f_out ∧
      (∀ x, f_out x = accF x + monF x * (qrVal c : ℝ)) := by
  dsimp only [polyTermNodes]
  by_cases hc0 : (c.n == 0) = true
  · simp only [hc0, ↓reduceIte]
    have hq0 : (qrVal c : ℝ) = 0 := by rw [qrVal_eq_div, show c.n = 0 by simpa using hc0]; simp
    exact ⟨[], accF, rfl, rfl, hlt_a, hacc, fun x => by rw [hq0]; ring⟩
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
    let fc : (Fin 2 → ℝ) → ℝ := fun _ => (qrVal c : ℝ)
    let fmul : (Fin 2 → ℝ) → ℝ := fun x => monF x * fc x
    let fadd : (Fin 2 → ℝ) → ℝ := fun x => accF x + fmul x
    refine ⟨[fadd, fmul, fc], fadd,
      fold_cons_eq rfl (fold_cons_eq (by simp only [evalOxFun2I, evalNodeFunI, mk2_2]; rw
        [idxGetI_cons_old _ _ _ hlt_m, hmon, idxGetI_cons_top]; rfl)
        (fold_cons_eq (by
          simp only [evalOxFun2I, evalNodeFunI, mk2_2, mkc_2]
          rw [idxGetI_cons_old _ _ _ (by simp; omega), idxGetI_cons_old _ _ _ hlt_a, hacc,
              show acc.length + 1 = (fc :: acc).length by simp, idxGetI_cons_top]) rfl)),
      rfl, by simp, by simpa [List.length_cons, Nat.add_assoc] using idxGetI_cons_top fadd (fmul ::
        fc :: acc), fun _ => rfl⟩

private theorem fold_polyTermsNodes :
    ∀ (terms : List (OxI.QR × Nat)) (accIdx : Nat) (fAcc : (Fin 2 → ℝ) → ℝ)
      (acc : List ((Fin 2 → ℝ) → ℝ)) (mons : List ((Fin 2 → ℝ) → ℝ)),
      terms.length = mons.length →
      OxI.idxGetG acc accIdx = some fAcc → accIdx < acc.length →
      (∀ (k : Nat) (h1 : k < terms.length) (h2 : k < mons.length),
        terms[k].2 < acc.length ∧ OxI.idxGetG acc terms[k].2 = some mons[k]) →
      ∃ (more : List ((Fin 2 → ℝ) → ℝ)) (fOut : (Fin 2 → ℝ) → ℝ),
        FoldI evalOxFun2I (polyTermsNodes terms accIdx acc.length).1 acc = some (more ++ acc) ∧
        more.length = (polyTermsNodes terms accIdx acc.length).1.length ∧
        (polyTermsNodes terms accIdx acc.length).2 < (more ++ acc).length ∧
        OxI.idxGetG (more ++ acc) (polyTermsNodes terms accIdx acc.length).2 = some fOut ∧
        (∀ x, fOut x = fAcc x + ((terms.zip mons).foldl (fun s p => s + p.2 x * (qrVal p.1.1 : ℝ))
          0))
  | [], _, fAcc, _, [], _, hacc, hacc_lt, _ => ⟨[], fAcc, rfl, rfl, hacc_lt, hacc, fun _ => by simp⟩
  | (c, m) :: rest, accIdx, fAcc, acc, fm :: mrest, hlen, hacc, hacc_lt, hmons => by
      have hm0 := hmons 0 (by simp) (by simp)
      obtain ⟨m1, f1, hft1, hlm1, ha1_lt, ha1_get, hf1_eq⟩ :=
        fold_polyTermNodes c m accIdx fm fAcc acc hm0.2 hacc hm0.1 hacc_lt
      set acc1 := m1 ++ acc; set a1 := (polyTermNodes c m accIdx acc.length).2
      have hlen1 : acc1.length = acc.length + (polyTermNodes c m accIdx acc.length).1.length := by
        simp [acc1, hlm1]; omega
      have hlenRest : rest.length = mrest.length := by
        simpa only [List.length_cons, Nat.succ.injEq] using hlen
      obtain ⟨m2, fOut, hft2, hlm2, ha2_lt, ha2_get, hf2_eq⟩ :=
        fold_polyTermsNodes rest a1 f1 acc1 mrest hlenRest ha1_get ha1_lt fun k h1 h2 => by
          have hk := hmons (k + 1) (by simp; omega) (by simp; omega)
          simp only [List.getElem_cons_succ] at hk
          refine ⟨by simp [acc1]; omega, ?_⟩
          rw [show acc1 = m1 ++ acc from rfl, idxGetI_append m1 acc _ hk.1]
          exact hk.2
      refine ⟨m2 ++ m1, fOut,
        by simp only [polyTermsNodes, ← hlen1]; simpa [acc1, List.append_assoc] using
          fold_append_chain hft1 hft2,
        by simp only [polyTermsNodes, List.length_append, hlm2, hlm1, ← hlen1, a1]; omega,
        by simp only [polyTermsNodes, ← hlen1]; simpa [acc1, List.append_assoc] using ha2_lt,
        by simp only [polyTermsNodes, ← hlen1]; simpa [acc1, List.append_assoc] using ha2_get, fun x
          => ?_⟩
      rw [hf2_eq x, hf1_eq x]
      have hshift : ∀ (l : List ((OxI.QR × Nat) × ((Fin 2 → ℝ) → ℝ))) (s0 : ℝ),
          l.foldl (fun s p => s + p.2 x * (qrVal p.1.1 : ℝ)) s0 = s0 + l.foldl (fun s p => s + p.2 x
            * (qrVal p.1.1 : ℝ)) 0 := by
        intro l; induction l with
        | nil => intro s0; simp
        | cons hd _ ih => intro s0; simp only [List.foldl_cons, zero_add]; rw [ih, ih (hd.2 x *
          (qrVal hd.1.1 : ℝ))]; ring
      simp only [List.zip_cons_cons, List.foldl_cons, zero_add]; rw [hshift (rest.zip mrest) (fm x *
        (qrVal c : ℝ))]; ring
  | [], _, _, _, _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _, _, _, [], hlen, _, _, _ => by simp at hlen

private theorem fold_poly2DSubTail (p : Poly2D) (accOx : Nat)
    (fOx : (Fin 2 → ℝ) → ℝ) (acc : List ((Fin 2 → ℝ) → ℝ))
    (hlen : 50 ≤ acc.length) (haccOx_lt : accOx < acc.length)
    (hy0 : OxI.idxGetG acc 0 = some (fun x => x 0))
    (hy3 : OxI.idxGetG acc 3 = some (fun x => x 1))
    (hox : OxI.idxGetG acc accOx = some fOx) :
    ∃ (f : (Fin 2 → ℝ) → ℝ) (rest : List ((Fin 2 → ℝ) → ℝ)),
      FoldI evalOxFun2I (poly2DSubTail p accOx acc.length) acc = some (f :: rest) ∧
      (∀ x, f x = fOx x - evalPoly2D p (x 0) (x 1)) := by
  unfold poly2DSubTail
  set B := acc.length
  have hB : acc.length = B := rfl
  obtain ⟨fm1, h_fm1⟩ := opaque_fn2 (fun _ => (qrVal p.m1 : ℝ))
  obtain ⟨fu1, h_fu1⟩ := opaque_fn2 (fun x => x 0 - fm1 x)
  obtain ⟨fm4, h_fm4⟩ := opaque_fn2 (fun _ => (qrVal p.m4 : ℝ))
  obtain ⟨fu4, h_fu4⟩ := opaque_fn2 (fun x => x 1 - fm4 x)
  obtain ⟨fu1_2, h_fu1_2⟩ := opaque_fn2 (fun x => fu1 x * fu1 x)
  obtain ⟨fu1u4, h_fu1u4⟩ := opaque_fn2 (fun x => fu1 x * fu4 x)
  obtain ⟨fu4_2, h_fu4_2⟩ := opaque_fn2 (fun x => fu4 x * fu4 x)
  obtain ⟨fu1_3, h_fu1_3⟩ := opaque_fn2 (fun x => fu1_2 x * fu1 x)
  obtain ⟨fu12u4, h_fu12u4⟩ := opaque_fn2 (fun x => fu1_2 x * fu4 x)
  obtain ⟨fu1u42, h_fu1u42⟩ := opaque_fn2 (fun x => fu1 x * fu4_2 x)
  obtain ⟨fu4_3, h_fu4_3⟩ := opaque_fn2 (fun x => fu4_2 x * fu4 x)
  obtain ⟨fu1_4, h_fu1_4⟩ := opaque_fn2 (fun x => fu1_3 x * fu1 x)
  obtain ⟨fu13u4, h_fu13u4⟩ := opaque_fn2 (fun x => fu1_3 x * fu4 x)
  obtain ⟨fu12u42, h_fu12u42⟩ := opaque_fn2 (fun x => fu1_2 x * fu4_2 x)
  obtain ⟨fu1u43, h_fu1u43⟩ := opaque_fn2 (fun x => fu1 x * fu4_3 x)
  obtain ⟨fu4_4, h_fu4_4⟩ := opaque_fn2 (fun x => fu4_3 x * fu4 x)
  obtain ⟨fu1_5, h_fu1_5⟩ := opaque_fn2 (fun x => fu1_4 x * fu1 x)
  obtain ⟨fu14u4, h_fu14u4⟩ := opaque_fn2 (fun x => fu1_4 x * fu4 x)
  obtain ⟨fu13u42, h_fu13u42⟩ := opaque_fn2 (fun x => fu1_3 x * fu4_2 x)
  obtain ⟨fu12u43, h_fu12u43⟩ := opaque_fn2 (fun x => fu1_2 x * fu4_3 x)
  obtain ⟨fu1u44, h_fu1u44⟩ := opaque_fn2 (fun x => fu1 x * fu4_4 x)
  obtain ⟨fu4_5, h_fu4_5⟩ := opaque_fn2 (fun x => fu4_4 x * fu4 x)
  obtain ⟨fc00, h_fc00⟩ := opaque_fn2 (fun _ => (qrVal p.c00 : ℝ))
  let setupList : List ((Fin 2 → ℝ) → ℝ) :=
    [fc00, fu4_5, fu1u44, fu12u43, fu13u42, fu14u4, fu1_5,
     fu4_4, fu1u43, fu12u42, fu13u4, fu1_4,
     fu4_3, fu1u42, fu12u4, fu1_3, fu4_2, fu1u4, fu1_2, fu4, fm4, fu1, fm1]
  let setupAcc : List ((Fin 2 → ℝ) → ℝ) := setupList ++ acc
  have hsetup : FoldI evalOxFun2I
      [mkc_2 p.m1, mk2_2 3 0 B, mkc_2 p.m4, mk2_2 3 3 (B + 2),
       mk2_2 4 (B + 1) (B + 1), mk2_2 4 (B + 1) (B + 3), mk2_2 4 (B + 3) (B + 3),
       mk2_2 4 (B + 4) (B + 1), mk2_2 4 (B + 4) (B + 3), mk2_2 4 (B + 1) (B + 6), mk2_2 4 (B + 6) (B
         + 3),
       mk2_2 4 (B + 7) (B + 1), mk2_2 4 (B + 7) (B + 3), mk2_2 4 (B + 4) (B + 6), mk2_2 4 (B + 1) (B
         + 10), mk2_2 4 (B + 10) (B + 3),
       mk2_2 4 (B + 11) (B + 1), mk2_2 4 (B + 11) (B + 3), mk2_2 4 (B + 7) (B + 6), mk2_2 4 (B + 4)
         (B + 10),
       mk2_2 4 (B + 1) (B + 15), mk2_2 4 (B + 15) (B + 3), mkc_2 p.c00] acc = some setupAcc := by
    rw [show acc = [] ++ acc from rfl]
    refine
      ox2_c h_fm1 <|
      ox2_sub (ox_old hB (by omega) hy0) (ox_new0 hB) h_fu1 <|
      ox2_c h_fm4 <|
      ox2_sub (ox_old hB (by omega) hy3) (ox_new hB (j := 2)) h_fu4 <|
      ox2_mul (ox_new hB (j := 1)) (ox_new hB (j := 1)) h_fu1_2 <|
      ox2_mul (ox_new hB (j := 1)) (ox_new hB (j := 3)) h_fu1u4 <|
      ox2_mul (ox_new hB (j := 3)) (ox_new hB (j := 3)) h_fu4_2 <|
      ox2_mul (ox_new hB (j := 4)) (ox_new hB (j := 1)) h_fu1_3 <|
      ox2_mul (ox_new hB (j := 4)) (ox_new hB (j := 3)) h_fu12u4 <|
      ox2_mul (ox_new hB (j := 1)) (ox_new hB (j := 6)) h_fu1u42 <|
      ox2_mul (ox_new hB (j := 6)) (ox_new hB (j := 3)) h_fu4_3 <|
      ox2_mul (ox_new hB (j := 7)) (ox_new hB (j := 1)) h_fu1_4 <|
      ox2_mul (ox_new hB (j := 7)) (ox_new hB (j := 3)) h_fu13u4 <|
      ox2_mul (ox_new hB (j := 4)) (ox_new hB (j := 6)) h_fu12u42 <|
      ox2_mul (ox_new hB (j := 1)) (ox_new hB (j := 10)) h_fu1u43 <|
      ox2_mul (ox_new hB (j := 10)) (ox_new hB (j := 3)) h_fu4_4 <|
      ox2_mul (ox_new hB (j := 11)) (ox_new hB (j := 1)) h_fu1_5 <|
      ox2_mul (ox_new hB (j := 11)) (ox_new hB (j := 3)) h_fu14u4 <|
      ox2_mul (ox_new hB (j := 7)) (ox_new hB (j := 6)) h_fu13u42 <|
      ox2_mul (ox_new hB (j := 4)) (ox_new hB (j := 10)) h_fu12u43 <|
      ox2_mul (ox_new hB (j := 1)) (ox_new hB (j := 15)) h_fu1u44 <|
      ox2_mul (ox_new hB (j := 15)) (ox_new hB (j := 3)) h_fu4_5 <|
      ox2_c h_fc00 rfl
  have hlenS : setupAcc.length = B + 23 := by
    simp only [setupAcc, setupList, List.length_append, List.length_cons, List.length_nil, B]
    omega
  let terms : List (OxI.QR × Nat) :=
    [(p.c10, B+1), (p.c01, B+3), (p.c20, B+4), (p.c11, B+5), (p.c02, B+6),
     (p.c30, B+7), (p.c21, B+8), (p.c12, B+9), (p.c03, B+10),
     (p.c40, B+11), (p.c31, B+12), (p.c22, B+13), (p.c13, B+14), (p.c04, B+15),
     (p.c50, B+16), (p.c41, B+17), (p.c32, B+18), (p.c23, B+19), (p.c14, B+20), (p.c05, B+21)]
  let mons : List ((Fin 2 → ℝ) → ℝ) :=
    [fu1, fu4, fu1_2, fu1u4, fu4_2, fu1_3, fu12u4, fu1u42, fu4_3,
     fu1_4, fu13u4, fu12u42, fu1u43, fu4_4, fu1_5, fu14u4, fu13u42, fu12u43, fu1u44, fu4_5]
  have hmons : ∀ (k : Nat) (h1 : k < terms.length) (h2 : k < mons.length),
      terms[k].2 < setupAcc.length ∧ OxI.idxGetG setupAcc terms[k].2 = some mons[k] := fun k h1 _ =>
        by
    have hltS : ∀ j < 23, B + j < setupAcc.length := fun j hj => by rw [hlenS]; omega
    dsimp only [terms, mons, setupAcc, setupList]
    match k with
    | 0 => exact ⟨hltS 1 (by decide), ox_new hB (j := 1)⟩
    | 1 => exact ⟨hltS 3 (by decide), ox_new hB (j := 3)⟩
    | 2 => exact ⟨hltS 4 (by decide), ox_new hB (j := 4)⟩
    | 3 => exact ⟨hltS 5 (by decide), ox_new hB (j := 5)⟩
    | 4 => exact ⟨hltS 6 (by decide), ox_new hB (j := 6)⟩
    | 5 => exact ⟨hltS 7 (by decide), ox_new hB (j := 7)⟩
    | 6 => exact ⟨hltS 8 (by decide), ox_new hB (j := 8)⟩
    | 7 => exact ⟨hltS 9 (by decide), ox_new hB (j := 9)⟩
    | 8 => exact ⟨hltS 10 (by decide), ox_new hB (j := 10)⟩
    | 9 => exact ⟨hltS 11 (by decide), ox_new hB (j := 11)⟩
    | 10 => exact ⟨hltS 12 (by decide), ox_new hB (j := 12)⟩
    | 11 => exact ⟨hltS 13 (by decide), ox_new hB (j := 13)⟩
    | 12 => exact ⟨hltS 14 (by decide), ox_new hB (j := 14)⟩
    | 13 => exact ⟨hltS 15 (by decide), ox_new hB (j := 15)⟩
    | 14 => exact ⟨hltS 16 (by decide), ox_new hB (j := 16)⟩
    | 15 => exact ⟨hltS 17 (by decide), ox_new hB (j := 17)⟩
    | 16 => exact ⟨hltS 18 (by decide), ox_new hB (j := 18)⟩
    | 17 => exact ⟨hltS 19 (by decide), ox_new hB (j := 19)⟩
    | 18 => exact ⟨hltS 20 (by decide), ox_new hB (j := 20)⟩
    | 19 => exact ⟨hltS 21 (by decide), ox_new hB (j := 21)⟩
    | _ + 20 => simp only [terms, List.length_cons, List.length_nil] at h1; omega
  have hget22 : OxI.idxGetG setupAcc (B + 22) = some fc00 := by
    dsimp only [setupAcc, setupList]
    exact ox_new hB (j := 22)
  obtain ⟨mAll, fPoly, hftAll, _, _, haFinal_get, hfPoly_eq⟩ :=
    fold_polyTermsNodes terms (B + 22) fc00 setupAcc mons rfl hget22 (by rw [hlenS]; omega) hmons
  set AFinal := mAll ++ setupAcc; set aFinal := (polyTermsNodes terms (B + 22) (B + 23)).2
  have hftAll' : FoldI evalOxFun2I (polyTermsNodes terms (B + 22) (B + 23)).1 setupAcc = some AFinal
    := by simpa [hlenS] using hftAll
  have hsubFold : FoldI evalOxFun2I [mk2_2 3 accOx aFinal] AFinal = some ((fun x => fOx x - fPoly x)
    :: AFinal) :=
    fold_cons_eq (by
      simp only [evalOxFun2I, evalNodeFunI, mk2_2]
      rw [idxGetI_append mAll setupAcc accOx (by omega), idxGetI_append setupList acc accOx
        haccOx_lt, hox,
          show OxI.idxGetG AFinal aFinal = some fPoly by simpa [hlenS, aFinal] using haFinal_get])
            rfl
  refine ⟨fun x => fOx x - fPoly x, AFinal, ?_, fun x => ?_⟩
  · simpa only [terms, aFinal] using fold_append_chain (fold_append_chain hsetup hftAll') hsubFold
  · dsimp only
    congr 1
    rw [hfPoly_eq x]
    simp only [terms, mons, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil]
    simp only [h_fc00, h_fu4_5, h_fu1u44, h_fu12u43, h_fu13u42, h_fu14u4, h_fu1_5,
      h_fu4_4, h_fu1u43, h_fu12u42, h_fu13u4, h_fu1_4, h_fu4_3, h_fu1u42, h_fu12u4, h_fu1_3,
      h_fu4_2, h_fu1u4, h_fu1_2, h_fu4, h_fm4, h_fu1, h_fm1, evalPoly2D]
    generalize x 0 - (qrVal p.m1 : ℝ) = u1
    generalize x 1 - (qrVal p.m4 : ℝ) = u4
    ring

private def cornerMidNodes (cfg : Poly2DCfg) (sig : Nat) : List (OxI.NNode 6) :=
  let b0 := 50
  let d0 := dihNodes 0 (sigBit sig 0) b0; let idx0 := b0 + d0.length - 1; let b1 := b0 + d0.length
  let d1 := dihNodes 1 (sigBit sig 1) b1; let idx1 := b1 + d1.length - 1; let b2 := b1 + d1.length
  let d2 := dihNodes 2 (sigBit sig 2) b2; let idx2 := b2 + d2.length - 1; let b3 := b2 + d2.length
  let d3 := dihNodes 3 (sigBit sig 3) b3; let idx3 := b3 + d3.length - 1; let b4 := b3 + d3.length
  let d4 := dihNodes 4 (sigBit sig 4) b4; let idx4 := b4 + d4.length - 1; let b5 := b4 + d4.length
  let d5 := dihNodes 5 (sigBit sig 5) b5; let idx5 := b5 + d5.length - 1; let base := b5 + d5.length
  let cVol : OxI.QR := if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩
  let cG : OxI.QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
  let cNegG : OxI.QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let tHead : List (OxI.NNode 6) :=
    [mkc cVol, mk2 4 38 base, mkc cG, mk2 4 45 (base + 2), mk2 2 (base + 1) (base + 3), mkc cNegG,
      mkc cfg.cB]
  let a0 := dihAccBlock cfg.lm0 true 0 (base + 5) (base + 6) (base + 4) idx0 (base + 7); let c1 :=
    base + 7 + a0.length
  let a1 := dihAccBlock true false 1 (base + 5) (base + 6) (c1 - 1) idx1 c1; let c2 := c1 +
    a1.length
  let a2 := dihAccBlock true false 2 (base + 5) (base + 6) (c2 - 1) idx2 c2; let c3 := c2 +
    a2.length
  let a3 := dihAccBlock cfg.lm3 false 3 (base + 5) (base + 6) (c3 - 1) idx3 c3; let c4 := c3 +
    a3.length
  let a4 := dihAccBlock true false 4 (base + 5) (base + 6) (c4 - 1) idx4 c4; let c5 := c4 +
    a4.length
  let a5 := dihAccBlock true false 5 (base + 5) (base + 6) (c5 - 1) idx5 c5
  d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ tHead ++ a0 ++ a1 ++ a2 ++ a3
    ++ a4 ++ a5

private theorem map_cornerConstant (q : OxI.QR) : castNoVar6To2 (mkc q) = mkc_2 q := rfl

private theorem map_cornerOperation (op a b : Nat) :
    castNoVar6To2 (mk2 op a b) = mk2_2 op a b := rfl

private theorem corner_dih_length (k : Nat) (shifted : Bool) (base : Nat) :
    (dihNodes k shifted base).length = if shifted then 19 else 15 := by
  unfold dihNodes
  generalize dihPerm k = permutation
  rcases permutation with ⟨i1, i2, i3, i4, i5, i6⟩
  cases shifted <;> rfl

private theorem corner_acc_length (isLin isZeroAxis : Bool) (k negG b acc dih start : Nat) :
    (dihAccBlock isLin isZeroAxis k negG b acc dih start).length =
      (if isLin then 5 else 3) + (if isZeroAxis then 1 else 0) := by
  cases isLin <;> cases isZeroAxis <;> rfl

private theorem corner2DNodes_eq_map (cfg : Poly2DCfg) (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    let mid6 := cornerMidNodes cfg sig
    let cur := 50 + mid6.length
    mkOxCorner2DNodes cfg sig s0 s1 s2 s3 =
      (prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3 ++ mid6.map castNoVar6To2) ++
        poly2DSubTail cfg.poly (cur - 1) cur := by
  unfold cornerMidNodes mkOxCorner2DNodes
  simp only [dih2DNodes_eq_map, dihAcc2DBlock_eq_map, List.length_map, List.map_append,
    List.append_assoc, List.map_cons, map_cornerConstant, map_cornerOperation,
    List.length_append,
    List.length_cons, List.cons_append, List.nil_append, List.append_cancel_left_eq,
    List.cons.injEq,
    true_and, Nat.reduceAdd, Nat.add_assoc, corner_dih_length, corner_acc_length,
    ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
  apply congrArg (fun n => poly2DSubTail cfg.poly (n - 1) n)
  omega

/-- Symbolic evaluation of `mkOxCorner2DNodes`. -/
theorem mkOxCorner2DNodes_eval {cfg : Poly2DCfg} {root : CBox2}
    (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∃ (f : (Fin 2 → ℝ) → ℝ) (rest : List ((Fin 2 → ℝ) → ℝ)),
      FoldI evalOxFun2I (mkOxCorner2DNodes cfg sig s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, box2Mem root x →
        f x = oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) - evalPoly2D cfg.poly (x 0) (x 1)) := by
  set oxCfg := cornerOxCfg cfg
  obtain ⟨acc0, hf0_6, hf0_2, hl0, hp0⟩ := fold_prelude2D_eq cfg s0 s1 s2 s3
  let b0 := 50
  let d0 := dihNodes 0 (sigBit sig 0) b0; let idx0 := b0 + d0.length - 1; let b1 := b0 + d0.length
  let d1 := dihNodes 1 (sigBit sig 1) b1; let idx1 := b1 + d1.length - 1; let b2 := b1 + d1.length
  let d2 := dihNodes 2 (sigBit sig 2) b2; let idx2 := b2 + d2.length - 1; let b3 := b2 + d2.length
  let d3 := dihNodes 3 (sigBit sig 3) b3; let idx3 := b3 + d3.length - 1; let b4 := b3 + d3.length
  let d4 := dihNodes 4 (sigBit sig 4) b4; let idx4 := b4 + d4.length - 1; let b5 := b4 + d4.length
  let d5 := dihNodes 5 (sigBit sig 5) b5; let idx5 := b5 + d5.length - 1; let base := b5 + d5.length
  let cVol : OxI.QR := if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩
  let cG : OxI.QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
  let cNegG : OxI.QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let tHead : List (OxI.NNode 6) :=
    [mkc cVol, mk2 4 38 base, mkc cG, mk2 4 45 (base + 2), mk2 2 (base + 1) (base + 3), mkc cNegG,
      mkc cfg.cB]
  let a0 := dihAccBlock cfg.lm0 true 0 (base + 5) (base + 6) (base + 4) idx0 (base + 7); let c1 :=
    base + 7 + a0.length
  let a1 := dihAccBlock true false 1 (base + 5) (base + 6) (c1 - 1) idx1 c1; let c2 := c1 +
    a1.length
  let a2 := dihAccBlock true false 2 (base + 5) (base + 6) (c2 - 1) idx2 c2; let c3 := c2 +
    a2.length
  let a3 := dihAccBlock cfg.lm3 false 3 (base + 5) (base + 6) (c3 - 1) idx3 c3; let c4 := c3 +
    a3.length
  let a4 := dihAccBlock true false 4 (base + 5) (base + 6) (c4 - 1) idx4 c4; let c5 := c4 +
    a4.length
  let a5 := dihAccBlock true false 5 (base + 5) (base + 6) (c5 - 1) idx5 c5
  let mid6 : List (OxI.NNode 6) := d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ tHead ++ a0 ++ a1 ++ a2 ++ a3
    ++ a4 ++ a5
  have hdih_no1 : ∀ k sh b, ∀ nd ∈ dihNodes k sh b, nd.op ≠ 1 := fun k sh b =>
    checkNodeNo1_sound (dihNodes k sh b) (by unfold dihNodes; cases sh <;> rfl)
  have hacc_no1 : ∀ il iz k n b a di cb, ∀ nd ∈ dihAccBlock il iz k n b a di cb, nd.op ≠ 1 :=
    fun il iz k n b a di cb => checkNodeNo1_sound (dihAccBlock il iz k n b a di cb)
      (by unfold dihAccBlock; cases il <;> cases iz <;> rfl)
  have hmid_no1 : ∀ nd ∈ mid6, nd.op ≠ 1 := fun nd hnd => by
    dsimp only [mid6] at hnd; simp only [List.mem_append] at hnd
    rcases hnd with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · exact hdih_no1 _ _ _ nd h
    · exact checkNodeNo1_sound tHead rfl nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
    · exact hacc_no1 _ _ _ _ _ _ _ _ nd h
  obtain ⟨fFull, restFull, hfoldFull, heqFull⟩ := mkOxNodes_eval hroot sig s0 s1 s2 s3
  let curLin := 50 + mid6.length
  let tLin : List (OxI.NNode 6) :=
    [mk2 2 1 2, mk2 2 4 5, mk2 2 curLin (curLin + 1), mkc OxI.dZero, mk2 4 0 (curLin + 3),
     mkc OxI.dZero, mk2 4 (curLin + 2) (curLin + 5), mk2 2 (curLin + 4) (curLin + 6),
     mkc OxI.dZero, mk2 2 (curLin + 7) (curLin + 8), mk2 2 (curLin - 1) (curLin + 9)]
  have hcur : c5 + a5.length = curLin := by
    dsimp only [curLin, mid6, c5, c4, c3, c2, c1, base, b5, b4, b3, b2, b1, b0, tHead]; simp only
      [List.length_append, List.length_cons, List.length_nil]; omega
  have hox_eq : mkOxNodes oxCfg sig s0 s1 s2 s3 = (preludeNodes s0 s1 s2 s3 ++ mid6) ++ tLin := by
    unfold mkOxNodes
    have : oxCfg.lmMask 0 = cfg.lm0 ∧ oxCfg.lmMask 1 = true ∧ oxCfg.lmMask 2 = true ∧ oxCfg.lmMask 3
      = cfg.lm3 ∧
      oxCfg.lmMask 4 = true ∧ oxCfg.lmMask 5 = true ∧ oxCfg.hasBump = false ∧ oxCfg.gHalf =
        cfg.gHalf ∧
      oxCfg.cB = cfg.cB ∧ oxCfg.cA = OxI.dZero ∧ oxCfg.cBb = OxI.dZero ∧ oxCfg.cC = OxI.dZero :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
      this.2.2.2.2.2.2.1,
      this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.1,
        this.2.2.2.2.2.2.2.2.2.2.1,
      this.2.2.2.2.2.2.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_nil,
        Nat.add_zero]
    change preludeNodes s0 s1 s2 s3 ++ d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ tHead ++ a0 ++ a1 ++ a2
      ++ a3 ++ a4 ++ a5 ++
      [mk2 2 1 2, mk2 2 4 5, mk2 2 (c5 + a5.length) (c5 + a5.length + 1), mkc OxI.dZero, mk2 4 0 (c5
          + a5.length + 3),
       mkc OxI.dZero, mk2 4 (c5 + a5.length + 2) (c5 + a5.length + 5), mk2 2 (c5 + a5.length + 4)
         (c5 + a5.length + 6),
       mkc OxI.dZero, mk2 2 (c5 + a5.length + 7) (c5 + a5.length + 8), mk2 2 (c5 + a5.length - 1)
         (c5 + a5.length + 9)] = _
    rw [hcur]; simp only [mid6, tLin, List.append_assoc]
  rw [hox_eq, fold_append] at hfoldFull
  cases hpreMid : FoldI evalOxFun6I (preludeNodes s0 s1 s2 s3 ++ mid6) [] with
  | none => rw [hpreMid] at hfoldFull; cases hfoldFull
  | some accMid =>
    rw [hpreMid, Option.bind_some] at hfoldFull
    have hfold_meta : ∀ (ns : List (OxI.NNode 6)) (a b : List ((Fin 6 → ℝ) → ℝ)),
        FoldI evalOxFun6I ns a = some b → b.length = a.length + ns.length ∧ ∃ m, b = m ++ a := by
      intro ns; induction ns with
      | nil => intro a b h; simp only [FoldI, Option.some.injEq] at h; subst h; exact ⟨by simp, [],
        rfl⟩
      | cons nd _ ih =>
        intro a b h; simp only [FoldI] at h
        cases hs : evalOxFun6I a nd with
        | none => rw [hs] at h; cases h
        | some g =>
          rw [hs] at h
          obtain ⟨hl, m, hm⟩ := ih (g :: a) b h
          refine ⟨?_, m ++ [g], by simpa [List.append_assoc] using hm⟩
          simp only [List.length_cons] at hl ⊢
          omega
    have hpreMid_len : accMid.length = curLin := by
      have h1 := (hfold_meta _ [] accMid hpreMid).1
      simp only [List.length_nil, Nat.zero_add, List.length_append] at h1
      have : (preludeNodes s0 s1 s2 s3).length = 50 := rfl; omega
    have hmid_fold : FoldI evalOxFun6I mid6 acc0 = some accMid := by
      rw [fold_append, hf0_6, Option.bind_some] at hpreMid
      exact hpreMid
    obtain ⟨_, mMid, hmMid⟩ := hfold_meta mid6 acc0 accMid hmid_fold
    have hpMid : PreludeInv accMid := by rw [hmMid]; exact hp0.append mMid
    cases haccMid_ne : accMid with
    | nil =>
      rw [haccMid_ne] at hpreMid_len
      dsimp only [curLin] at hpreMid_len
      simp only [List.length_nil] at hpreMid_len
      omega
    | cons fOx6 accMidRest =>
      have htopOx : OxI.idxGetG accMid (curLin - 1) = some fOx6 := by
        rw [show curLin - 1 = accMidRest.length by rw [← hpreMid_len, haccMid_ne]; simp,
          haccMid_ne]; exact idxGetI_cons_top fOx6 accMidRest
      have hlin_eval : ∀ x, fFull x = fOx6 x := by
        have htop : OxI.idxGetG accMid (accMid.length - 1) = some fOx6 := by rwa [hpreMid_len]
        obtain ⟨fLin, restLin, hFold, hValue⟩ :=
          fold_oxLinearTail oxCfg fOx6 accMid hpMid htop
        have hfLin : FoldI evalOxFun6I tLin accMid = some (fLin :: restLin) := by
          simpa only [tLin, hpreMid_len, oxCfg, cornerOxCfg] using hFold
        rw [hfLin, Option.some.injEq] at hfoldFull
        have hfEq := (List.cons.inj hfoldFull).1
        have hq0 : (qrVal OxI.dZero : ℝ) = 0 := by norm_num [OxI.dZero, qrVal]
        intro x
        rw [← hfEq, hValue]
        change fOx6 x + ((x 0 * (qrVal OxI.dZero : ℝ) +
          ((x 1 + x 2) + (x 4 + x 5)) * (qrVal OxI.dZero : ℝ)) + (qrVal OxI.dZero : ℝ)) = fOx6 x
        simp [hq0]
      set accMid2 := accMid.map (pullY cfg)
      have hfoldMid2 : FoldI evalOxFun2I (prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3 ++
        mid6.map castNoVar6To2) [] = some accMid2 := by
        rw [fold_append, hf0_2, Option.bind_some, fold_castNoVar cfg mid6 acc0 hmid_no1, hmid_fold];
          rfl
      have hlen2 : accMid2.length = curLin := by simp [accMid2, hpreMid_len]
      obtain ⟨fOut, restOut, htail2, heqOut⟩ := fold_poly2DSubTail cfg.poly (curLin - 1) (pullY cfg
        fOx6) accMid2
        (by simp [accMid2, hpMid.hlen]) (by simp [accMid2, hpreMid_len]; dsimp [curLin]; omega)
        (by simp only [accMid2, idxGetI_map, hpMid.hyN 0 (by omega)]; rfl)
        (by simp only [accMid2, idxGetI_map, hpMid.hyN 3 (by omega)]; rfl)
        (by simp only [accMid2, idxGetI_map, htopOx]; rfl)
      have hnodes2 : mkOxCorner2DNodes cfg sig s0 s1 s2 s3 =
          (prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3 ++ mid6.map castNoVar6To2) ++
            poly2DSubTail cfg.poly (curLin - 1) accMid2.length := by
        rw [hlen2]
        exact corner2DNodes_eq_map cfg sig s0 s1 s2 s3
      exact ⟨fOut, restOut, by rw [hnodes2, fold_append, hfoldMid2, Option.bind_some]; exact htail2,
        fun x hx => by rw [heqOut x, pullY, ← hlin_eval (embedY cfg x), heqFull (embedY cfg x)
          (embedY_mem_box6 hx)]⟩

theorem mkOxCorner2DNodes_vocab (cfg : Poly2DCfg) (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkOxCorner2DNodes cfg sig s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  unfold mkOxCorner2DNodes at hnd; simp only [List.mem_append] at hnd
  have hd : ∀ k sh b, ∀ m ∈ dih2DNodes k sh b, m.op ≤ 7 ∨ m.op = 11 := fun k sh b =>
    checkNodeVocab_sound (dih2DNodes k sh b) (by unfold dih2DNodes; cases sh <;> rfl)
  have ha : ∀ il iz k n b a di cb, ∀ m ∈ dihAcc2DBlock il iz k n b a di cb, m.op ≤ 7 ∨ m.op = 11 :=
    fun il iz k n b a di cb => checkNodeVocab_sound (dihAcc2DBlock il iz k n b a di cb)
      (by unfold dihAcc2DBlock; cases il <;> cases iz <;> rfl)
  have hps : ∀ (terms : List (OxI.QR × Nat)) (accIdx curBase : Nat) (x : OxI.NNode 2),
      x ∈ (polyTermsNodes terms accIdx curBase).1 → x.op ≤ 7 ∨ x.op = 11 := by
    intro terms; induction terms with
    | nil => intro _ _ _ h; simp [polyTermsNodes] at h
    | cons hd tl ih =>
      intro accIdx curBase x h; simp only [polyTermsNodes, List.mem_append] at h
      rcases h with h | h
      · unfold polyTermNodes at h; split at h
        · simp at h
        · exact checkNodeVocab_sound _ rfl x h
      · exact ih _ _ x h
  rcases hnd with ((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact checkNodeVocab_sound (prelude2DNodes cfg.w2 cfg.w3 cfg.w5 cfg.w6 s0 s1 s2 s3) rfl nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact hd _ _ _ nd h
  · exact checkNodeVocab_sound _ rfl nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · exact ha _ _ _ _ _ _ _ _ nd h
  · unfold poly2DSubTail at h; simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact checkNodeVocab_sound _ rfl nd h
    · exact hps _ _ _ nd h
    · exact checkNodeVocab_sound _ rfl nd h

/-! ## 3. 2D Leaf, Batch, Tree, and Master Corner Theorem `oxCorner2D_gt_poly` -/

private theorem box2SubB_mem {bSub bSup : CBox2} (h : box2SubB bSub bSup = true)
    {x : Fin 2 → ℝ} (hx : box2Mem bSub x) : box2Mem bSup x := by
  unfold box2SubB at h; simp only [Bool.and_eq_true] at h
  intro i; fin_cases i
  · exact ⟨le_trans (by exact_mod_cast (qrVal_le _ _).mp h.1.1.1) (hx 0).1,
           le_trans (hx 0).2 (by exact_mod_cast (qrVal_le _ _).mp h.1.1.2)⟩
  · exact ⟨le_trans (by exact_mod_cast (qrVal_le _ _).mp h.1.2) (hx 1).1,
           le_trans (hx 1).2 (by exact_mod_cast (qrVal_le _ _).mp h.2)⟩

theorem checkLeaf2D_sound {cfg : Poly2DCfg} {root : CBox2}
    (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    {lf : Leaf2D} (hchk : checkLeaf2D cfg root lf = true) :
    ∀ x, box2Mem (leaf2DBox lf) x →
      evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) := by
  unfold checkLeaf2D at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hpack⟩ := hchk
  have hle : ∀ i : Fin 2, qrVal ((vec2 lf.lo0 lf.lo1) i) ≤ qrVal ((vec2 lf.hi0 lf.hi1) i) := by
    unfold box2ValidB leaf2DBox at hval; simp only [Bool.and_eq_true] at hval
    intro i
    fin_cases i
    · exact (qrVal_le _ _).mp hval.1
    · exact (qrVal_le _ _).mp hval.2
  obtain ⟨ff, _, hfoldF, heqF⟩ := mkOxCorner2DNodes_eval hroot lf.sig lf.s0 lf.s1 lf.s2 lf.s3
  have hpos := pCheckFuseSymK2S_pos_2D
    (lo := vec2 lf.lo0 lf.lo1) (hi := vec2 lf.hi0 lf.hi1) (cert := mkOxCorner2DCert cfg lf) (wp :=
      wpOfLeaf2D lf)
    hle (fun _ => rfl) (fun i => qrVal_le_packQRup (qrRad ((vec2 lf.lo0 lf.lo1) i) ((vec2 lf.hi0
      lf.hi1) i)))
    (mkOxCorner2DNodes_vocab cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3) hfoldF hpack
  intro x hx; have hgt := hpos x hx; rw [heqF x (box2SubB_mem hsub hx)] at hgt; linarith

theorem checkTree2D_sound (P : (Fin 2 → ℝ) → Prop) (certBoxes : Array CBox2)
    (hcert : ∀ idx (h : idx < certBoxes.size), ∀ x, box2Mem (certBoxes[idx]) x → P x) :
    ∀ (t : Tree2D) (cur : CBox2), checkTree2D certBoxes cur t = true → ∀ x, box2Mem cur x → P x
  | .cert idx, cur, hchk, x, hx => by
      simp only [checkTree2D] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by by_contra h; simp [Array.getElem?_eq_none
          (Nat.le_of_not_lt h)] at hget
        rw [Array.getElem?_eq_getElem hlt] at hget; cases hget
        exact hcert idx hlt x (box2SubB_mem hchk hx)
  | .node d c l r, cur, hchk, x, hx => by
      simp only [checkTree2D, Bool.and_eq_true] at hchk
      rcases le_total (x d) (qrVal c : ℝ) with hle | hge
      · exact checkTree2D_sound P certBoxes hcert l (box2SplitLeft cur d c) hchk.1 x fun i => by
          by_cases hid : i = d
          · subst hid
            simpa only [box2SplitLeft, eq_self, ite_true] using And.intro (hx i).1 hle
          · simpa only [box2SplitLeft, ite_eq_right hid] using hx i
      · exact checkTree2D_sound P certBoxes hcert r (box2SplitRight cur d c) hchk.2 x fun i => by
          by_cases hid : i = d
          · subst hid
            simpa only [box2SplitRight, eq_self, ite_true] using And.intro hge (hx i).2
          · simpa only [box2SplitRight, ite_eq_right hid] using hx i

theorem oxRootCond_of_checkCornerRoot2DB (cfg : Poly2DCfg) (root : CBox2)
    (h : checkCornerRoot2DB cfg root = true) :
    OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root) := by
  unfold checkCornerRoot2DB at h; simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hdirect | ⟨⟨⟨hLL, hLR⟩, hRL⟩, hRR⟩
  · exact oxRootCond_of_checkOxRootB _ _ hdirect
  · set m0 := qrMid (root.lo 0) (root.hi 0); set m1 := qrMid (root.lo 1) (root.hi 1)
    have hcover : ∀ x, (embedCornerBox6 cfg root).mem x →
        ∃ b, OxRootCond (cornerOxCfg cfg) b ∧ b.mem x := fun x hx => by
      rcases le_total (x 0) (qrVal m0 : ℝ) with h0 | h0 <;> rcases le_total (x 3) (qrVal m1 : ℝ)
        with h3 | h3
      · refine ⟨_, oxRootCond_of_checkOxRootB _ _ hLL, ?_⟩
        intro i
        fin_cases i
        · exact ⟨(hx 0).1, h0⟩
        · exact hx 1
        · exact hx 2
        · exact ⟨(hx 3).1, h3⟩
        · exact hx 4
        · exact hx 5
      · refine ⟨_, oxRootCond_of_checkOxRootB _ _ hLR, ?_⟩
        intro i
        fin_cases i
        · exact ⟨(hx 0).1, h0⟩
        · exact hx 1
        · exact hx 2
        · exact ⟨h3, (hx 3).2⟩
        · exact hx 4
        · exact hx 5
      · refine ⟨_, oxRootCond_of_checkOxRootB _ _ hRL, ?_⟩
        intro i
        fin_cases i
        · exact ⟨h0, (hx 0).2⟩
        · exact hx 1
        · exact hx 2
        · exact ⟨(hx 3).1, h3⟩
        · exact hx 4
        · exact hx 5
      · refine ⟨_, oxRootCond_of_checkOxRootB _ _ hRR, ?_⟩
        intro i
        fin_cases i
        · exact ⟨h0, (hx 0).2⟩
        · exact hx 1
        · exact hx 2
        · exact ⟨h3, (hx 3).2⟩
        · exact hx 4
        · exact hx 5
    exact ⟨fun x hx => let ⟨_, hc, hbx⟩ := hcover x hx; hc.delta_ge50 x hbx,
           fun x hx => let ⟨_, hc, hbx⟩ := hcover x hx; hc.coord_pos x hbx,
           fun x hx => let ⟨_, hc, hbx⟩ := hcover x hx; hc.coord_ge2 x hbx,
           fun x hx => let ⟨_, hc, hbx⟩ := hcover x hx; hc.lm_ok x hbx,
           fun x hx => let ⟨_, hc, hbx⟩ := hcover x hx; hc.shift_ok x hbx⟩

/-- **MASTER ONE-SHOT 2D CORNER POLYNOMIAL THEOREM (`PJet 2`)**. -/
theorem oxCorner2D_gt_poly (cfg : Poly2DCfg) (root : CBox2)
    (batches : List (List Leaf2D)) (tree : Tree2D)
    (hrootB : checkCornerRoot2DB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkLeaf2DBatch cfg root b = true)
    (htree : checkTree2D ((batches.flatten.map leaf2DBox).toArray) root tree = true) :
    ∀ y1 y4 : ℝ,
      (qrVal (root.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrVal (root.hi 0) : ℝ) →
      (qrVal (root.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrVal (root.hi 1) : ℝ) →
      evalPoly2D cfg.poly y1 y4 <
        oxGenFCfg (cornerOxCfg cfg)
          (vec6 y1 (qrVal cfg.w2 : ℝ) (qrVal cfg.w3 : ℝ) y4 (qrVal cfg.w5 : ℝ) (qrVal cfg.w6 : ℝ))
            := by
  have hroot := oxRootCond_of_checkCornerRoot2DB cfg root hrootB
  refine fun y1 y4 h1l h1h h4l h4h =>
    checkTree2D_sound _ _ (fun idx _ x hx => by
      obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp (by simp : ((batches.flatten.map
        leaf2DBox).toArray)[idx] ∈ batches.flatten.map leaf2DBox)
      obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
      rw [← hbox_eq] at hx
      exact checkLeaf2D_sound hroot (List.all_eq_true.mp (hbatches b hb_mem) lf hlf_b) x hx)
      tree root htree (vec2 y1 y4) fun i => by
        fin_cases i
        · exact ⟨h1l, h1h⟩
        · exact ⟨h4l, h4h⟩

end Kepler.Nli.OxCompact.Masters
