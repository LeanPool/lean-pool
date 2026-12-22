/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AzimTau

/-!
# Sound S7Azim Prune

Pure-Abstract Soundness Helpers for `CheckerS7Azim.pruneAzimTauS7A`
  (`Kepler.Graphs.StaticCert.SoundS7AzimPrune`).

  ZERO imports of `FAN`, `Text.Local`, or `ArchiveData`!
  True Standard Three: `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

/-! ## §1 Column Assignment & `listPairs` / `cong` Shift Helpers -/

theorem cong_shift_getElem {f F : List ℕ} {φ : ℕ → ℕ} (hc : cong (f.map φ) F)
    {j : ℕ} (hj : j < f.length) :
    ∃ (jF : ℕ) (hjF : jF < F.length),
      F.length = f.length ∧
      F[jF]'hjF = φ (f[j]'hj) ∧
      F[(jF + 1) % F.length]'(Nat.mod_lt _ (by omega)) =
        φ (f[(j + 1) % f.length]'(Nat.mod_lt _ (by omega))) ∧
      F[(jF + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega)) =
        φ (f[(j + f.length - 1) % f.length]'(Nat.mod_lt _ (by omega))) := by
  obtain ⟨n, hn⟩ := hc
  have hlen : F.length = f.length := by rw [hn, List.length_rotate, List.length_map]
  have hpos : 0 < f.length := by omega
  let jF := (j + (f.length - n % f.length)) % f.length
  have hjF : jF < F.length := by rw [hlen]; exact Nat.mod_lt _ hpos
  have hadd_n : ∀ a, ((a + (f.length - n % f.length)) % f.length + n) % f.length = a % f.length :=
    by
    intro a
    rw [Nat.add_mod ((a + (f.length - n % f.length)) % f.length), Nat.mod_mod, ← Nat.add_mod]
    have hdm := Nat.div_add_mod n f.length
    have hm : n % f.length ≤ f.length := le_of_lt (Nat.mod_lt n hpos)
    have heq : a + (f.length - n % f.length) + n = a + (n / f.length + 1) * f.length := by
      have : (n / f.length + 1) * f.length = f.length * (n / f.length) + f.length := by ring
      omega
    rw [heq, Nat.add_mul_mod_self_right]
  have hget : ∀ idx (hidx : idx < F.length),
      F[idx]'hidx = φ (f[(idx + n) % f.length]'(Nat.mod_lt _ hpos)) := by
    intro idx hidx
    have h1 : F[idx]'hidx = ((f.map φ).rotate n)[idx]'(by rwa [← hn]) := by subst hn; rfl
    rw [h1, List.getElem_rotate]; simp only [List.length_map, List.getElem_map]
  refine ⟨jF, hjF, hlen, ?_, ?_, ?_⟩
  · rw [hget jF hjF]; congr 2
    have h1 := hadd_n j
    simp only [jF]
    rw [Nat.mod_eq_of_lt hj] at h1
    exact h1
  · rw [hget]; congr 2
    rw [hlen, Nat.add_mod ((jF + 1) % f.length), Nat.mod_mod, ← Nat.add_mod,
        show jF + 1 + n = (jF + n) + 1 by omega,
        Nat.add_mod (jF + n), hadd_n j, ← Nat.add_mod]
  · rw [hget]; congr 2
    rw [hlen, Nat.add_mod ((jF + f.length - 1) % f.length), Nat.mod_mod, ← Nat.add_mod,
        show jF + f.length - 1 + n = (jF + n) + (f.length - 1) by omega,
        Nat.add_mod (jF + n), hadd_n j, ← Nat.add_mod,
        show j + (f.length - 1) = j + f.length - 1 by omega]

theorem sum_map_listPairs_rotate (g : ℕ × ℕ → ℝ) (l : List ℕ) (n : ℕ) :
    ((listPairs (l.rotate n)).map g).sum = ((listPairs l).map g).sum := by
  rw [listPairs_rotate]
  exact ((List.rotate_perm (listPairs l) n).map g).sum_eq

private theorem list_sum_range_getElem {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ j ∈ Finset.range l.length, if hj : j < l.length then f (l[j]'hj) else 0 := by
  have haux : ∀ (k : ℕ), k ≤ l.length →
      ((l.take k).map f).sum = ∑ j ∈ Finset.range k, if hj : j < l.length then f (l[j]'hj) else 0 :=
        by
    intro k; induction k with
    | zero => intros; simp
    | succ k ih =>
      intro hk
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih (by omega), Finset.sum_range_succ,
        dite_eq_left (by omega)]
  simpa [List.take_of_length_le (le_refl _)] using haux l.length (le_refl _)

theorem sum_map_listPairs_range (g : ℕ × ℕ → ℝ) (l : List ℕ) :
    ((listPairs l).map g).sum =
      ∑ j ∈ Finset.range l.length,
        if hj : j < l.length then
          g (l[j]'hj, l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega)))
        else 0 := by
  rw [list_sum_range_getElem (listPairs l) g]
  have hplen : (listPairs l).length = l.length := listPairs_length l
  rw [show Finset.range (listPairs l).length = Finset.range l.length by rw [hplen]]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjl : j < l.length := Finset.mem_range.mp hj
  rw [dite_eq_left (by omega : j < (listPairs l).length), dite_eq_left hjl, listPairs_getElem hjl]

private theorem zipIdx_mem_getElem {α : Type*} {l : List α} {k : ℕ} {p : α × ℕ}
    (hp : p ∈ l.zipIdx k) : k ≤ p.2 ∧ p.2 - k < l.length ∧ l[p.2 - k]'(by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
      have hil : i < l.length := by simpa using hi
      rw [List.getElem_zipIdx] at heq
      have : k + i = p.2 := congrArg Prod.snd heq; omega) = p.1 := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
  have hil : i < l.length := by simpa using hi
  rw [List.getElem_zipIdx] at heq
  have hp1 : l[i]'hil = p.1 := congrArg Prod.fst heq
  have hp2 : k + i = p.2 := congrArg Prod.snd heq
  exact ⟨by omega, by omega, by simpa [show p.2 - k = i by omega] using hp1⟩

theorem filter_listPairs_sum_eq_zipIdx {f : List ℕ} {φ : ℕ → ℕ} {F : List ℕ}
    (hc : cong (f.map φ) F) (g : ℕ × ℕ → ℝ) (v : ℕ)
    (hinj : ∀ u ∈ f, φ u = φ v → u = v) :
    (((f.zipIdx 0).filter (fun p => Nat.beq p.1 v)).map
      (fun p => if hp : p.2 < f.length then g (φ (f[p.2]'hp), φ (f[(p.2 + 1) % f.length]'(Nat.mod_lt
        _ (by omega)))) else 0)).sum =
    (((listPairs F).filter (fun d => Nat.beq d.1 (φ v))).map g).sum := by
  obtain ⟨n, hn⟩ := hc
  have hperm : (listPairs F).Perm (listPairs (f.map φ)) := by
    rw [hn, listPairs_rotate]; exact List.rotate_perm _ n
  rw [((hperm.filter _).map g).sum_eq]
  have hmap : (f.zipIdx 0).map (fun p => if hp : p.2 < f.length then (φ (f[p.2]'hp), φ (f[(p.2 + 1)
    % f.length]'(Nat.mod_lt _ (by omega)))) else (0, 0)) =
      listPairs (f.map φ) := by
    apply List.ext_getElem
    · simp [listPairs_length]
    · intro i hi1 hi2
      have hif : i < f.length := by simpa [listPairs_length] using hi2
      rw [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, dite_eq_left hif,
          listPairs_getElem (by simpa using hif)]
      simp only [List.length_map, List.getElem_map]
  rw [← hmap, List.filter_map, List.map_map]
  have hc_f : (f.zipIdx 0).filter (fun p => Nat.beq p.1 v) =
      (f.zipIdx 0).filter ((fun d => Nat.beq d.1 (φ v)) ∘
        fun p => if hp : p.2 < f.length then (φ (f[p.2]'hp), φ (f[(p.2 + 1) % f.length]'(Nat.mod_lt
          _ (by omega)))) else (0, 0)) := by
    refine List.filter_congr fun p hp => ?_
    obtain ⟨_, hpl, hpeq⟩ := zipIdx_mem_getElem hp
    simp only [Nat.sub_zero] at hpl hpeq
    simp only [Function.comp_apply, dite_eq_left hpl, hpeq]
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.beq_eq]
    exact ⟨fun h => by rw [h], fun h => hinj p.1 (hpeq ▸ List.getElem_mem hpl) h⟩
  rw [hc_f]
  congr 1; refine List.map_congr_left fun p hp => ?_
  have hpl : p.2 < f.length := by simpa using (zipIdx_mem_getElem (List.mem_filter.mp hp).1).2.1
  simp [Function.comp_apply, dite_eq_left hpl]

/-! ## §2 Recursive Column Value Builders (Zero Index Inversion!) -/

/-- Read a real dart quantity by its index in the concatenated face cycles. -/
noncomputable def azDartValFrom (g : ℕ × ℕ → ℝ) (φ : ℕ → ℕ) : List (List ℕ) → ℕ → ℝ
  | [], _ => 0
  | f :: fs, idx =>
    if hj : idx < f.length then
      g (φ (f[idx]'hj), φ (f[(idx + 1) % f.length]'(Nat.mod_lt _ (by omega))))
    else
      azDartValFrom g φ fs (idx - f.length)

theorem azDartValFrom_off (g : ℕ × ℕ → ℝ) (φ : ℕ → ℕ) :
    ∀ (fs : List (List ℕ)) (fi : ℕ) (hfi : fi < fs.length) (j : ℕ) (hj : j < (fs[fi]'hfi).length),
      azDartValFrom g φ fs (((fs.take fi).map List.length).sum + j) =
        g (φ ((fs[fi]'hfi)[j]'hj), φ ((fs[fi]'hfi)[(j + 1) % (fs[fi]'hfi).length]'(Nat.mod_lt _ (by
          omega)))) := by
  intro fs; induction fs with
  | nil => intro fi hfi; simp at hfi
  | cons f fs ih =>
    intro fi hfi j hj
    cases fi with
    | zero =>
      have hj' : j < f.length := by simpa using hj
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.getElem_cons_zero, azDartValFrom, dite_eq_left hj']
    | succ fi' =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, azDartValFrom,
        List.getElem_cons_succ]
      have hn : ¬(f.length + ((fs.take fi').map List.length).sum + j < f.length) := by omega
      rw [dite_eq_right hn]
      rw [show f.length + ((fs.take fi').map List.length).sum + j - f.length =
          ((fs.take fi').map List.length).sum + j by omega]
      simpa using ih fi' (by simpa using hfi) j (by simpa using hj)

/-- Sum the given dart quantity over the listed faces and the darts starting at a selected
vertex. -/
noncomputable def azHoleDartSum (g : ℕ × ℕ → ℝ) (Fs : List (List ℕ)) (x : ℕ) : ℝ :=
  (((Fs.flatMap listPairs).filter (fun d => Nat.beq d.1 x)).map g).sum

/-- Read the combined dart quantity for the indexed boundary entry of an open face. -/
noncomputable def azHoleValFrom (g : ℕ × ℕ → ℝ) (φ : ℕ → ℕ) :
    List (List ℕ) → List (List (List ℕ)) → ℕ → ℝ
  | [], _, _ => 0
  | _, [], _ => 0
  | h :: hs, Fs :: Fss, idx =>
    if hj : idx < h.length then
      azHoleDartSum g Fs (φ (h[idx]'hj))
    else
      azHoleValFrom g φ hs Fss (idx - h.length)

theorem azHoleValFrom_off (g : ℕ × ℕ → ℝ) (φ : ℕ → ℕ) :
    ∀ (hs : List (List ℕ)) (HF : List (List (List ℕ))) (_hlen : HF.length = hs.length)
      (hi : ℕ) (hhi : hi < hs.length) (j : ℕ) (hj : j < (hs[hi]'hhi).length),
      azHoleValFrom g φ hs HF (((hs.take hi).map List.length).sum + j) =
        azHoleDartSum g (HF[hi]'(by omega)) (φ ((hs[hi]'hhi)[j]'hj)) := by
  intro hs; induction hs with
  | nil => intro _ _ hi hhi; simp at hhi
  | cons h hs ih =>
    intro HF hlen hi hhi j hj
    cases HF with
    | nil => simp at hlen
    | cons Fs Fss =>
      cases hi with
      | zero =>
        have hj' : j < h.length := by simpa using hj
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
          List.getElem_cons_zero, azHoleValFrom, dite_eq_left hj']
      | succ hi' =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, azHoleValFrom,
          List.getElem_cons_succ]
        have hn : ¬(h.length + ((hs.take hi').map List.length).sum + j < h.length) := by omega
        rw [dite_eq_right hn]
        rw [show h.length + ((hs.take hi').map List.length).sum + j - h.length =
            ((hs.take hi').map List.length).sum + j by omega]
        simpa using ih Fss (by simpa using hlen) hi' (by simpa using hhi) j (by simpa using hj)

open Classical in
/-- Recover an edge length from its undirected index and the relabeled witness. -/
noncomputable def azEdgeVal {L : fgraph ℕ} (W : AzimTauWitness L) (φ : ℕ → ℕ) (nv idx : ℕ) : ℝ :=
  if h : ∃ u v, u < v ∧ v < nv ∧ azEIdx u v = idx then
    let u := h.choose
    let v := h.choose_spec.choose
    if (2 : ℝ) ≤ W.e (φ u, φ v) ∧ W.e (φ u, φ v) ≤ (2.52 : ℝ) then W.e (φ u, φ v) else 2
  else 2

theorem azEIdx_inj_lt {u1 v1 u2 v2 : ℕ} (h1 : u1 < v1) (h2 : u2 < v2)
    (heq : azEIdx u1 v1 = azEIdx u2 v2) : u1 = u2 ∧ v1 = v2 := by
  have htri : ∀ a b, a < b → b * (b - 1) / 2 ≤ b * (b - 1) / 2 + a ∧
      b * (b - 1) / 2 + a < (b + 1) * b / 2 := by
    intro a b hab
    have hd1 : 2 ∣ b * (b - 1) := (Nat.even_mul_pred_self b).two_dvd
    have hd2 : 2 ∣ (b + 1) * b := by
      have := (Nat.even_mul_pred_self (b + 1)).two_dvd
      simpa [Nat.add_sub_cancel] using this
    have hmul : b * (b - 1) + 2 * b = (b + 1) * b := by
      cases b with | zero => omega | succ b' => simp only [Nat.add_sub_cancel]; ring
    rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩; omega
  have ha1 : azEIdx u1 v1 = v1 * (v1 - 1) / 2 + u1 := by
    unfold azEIdx; simp only [Nat.ble_eq.mpr (le_of_lt h1), ↓reduceIte]; rfl
  have ha2 : azEIdx u2 v2 = v2 * (v2 - 1) / 2 + u2 := by
    unfold azEIdx; simp only [Nat.ble_eq.mpr (le_of_lt h2), ↓reduceIte]; rfl
  rw [ha1, ha2] at heq
  have hv_eq : v1 = v2 := by
    by_contra hne
    have hmono : ∀ x y, x < y → (x + 1) * x / 2 ≤ y * (y - 1) / 2 := fun x y hxy =>
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := (htri u1 v1 h1).2; have := hmono v1 v2 hlt; have := (htri u2 v2 h2).1; omega
    · have := (htri u2 v2 h2).2; have := hmono v2 v1 hgt; have := (htri u1 v1 h1).1; omega
  subst hv_eq; exact ⟨by omega, rfl⟩

theorem azEdgeVal_bounds {L : fgraph ℕ} (W : AzimTauWitness L) (φ : ℕ → ℕ) (nv idx : ℕ) :
    (2 : ℝ) ≤ azEdgeVal W φ nv idx ∧ azEdgeVal W φ nv idx ≤ (2.52 : ℝ) := by
  unfold azEdgeVal
  by_cases h1 : ∃ u v, u < v ∧ v < nv ∧ azEIdx u v = idx
  · rw [dite_eq_left h1]
    dsimp only
    by_cases h2 : (2 : ℝ) ≤ W.e (φ h1.choose, φ h1.choose_spec.choose) ∧ W.e (φ h1.choose, φ
      h1.choose_spec.choose) ≤ (2.52 : ℝ)
    · rw [ite_eq_left h2]; exact h2
    · rw [ite_eq_right h2]; norm_num
  · rw [dite_eq_right h1]; norm_num

theorem azEdgeVal_eq {L : fgraph ℕ} (W : AzimTauWitness L) (φ : ℕ → ℕ) {nv u v : ℕ}
    (hu : u < nv) (hv : v < nv) (hne : u ≠ v)
    (hb : (2 : ℝ) ≤ W.e (φ u, φ v) ∧ W.e (φ u, φ v) ≤ (2.52 : ℝ)) :
    azEdgeVal W φ nv (azEIdx u v) = W.e (φ u, φ v) := by
  have hord : ∃ a b, a < b ∧ b < nv ∧ azEIdx a b = azEIdx u v ∧ W.e (φ a, φ b) = W.e (φ u, φ v) :=
    by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨u, v, hlt, hv, rfl, rfl⟩
    · exact ⟨v, u, hgt, hu, azEIdx_sym v u, W.he_sym (φ v) (φ u)⟩
  obtain ⟨a, b, hab, hbn, hidx, hev⟩ := hord
  have hex : ∃ x y, x < y ∧ y < nv ∧ azEIdx x y = azEIdx u v := ⟨a, b, hab, hbn, hidx⟩
  unfold azEdgeVal; rw [dite_eq_left hex]
  obtain ⟨h1, _, h3⟩ := hex.choose_spec.choose_spec
  obtain ⟨hcu, hcv⟩ := azEIdx_inj_lt h1 hab (h3.trans hidx.symm)
  have hpair : (hex.choose, hex.choose_spec.choose) = (a, b) := Prod.ext hcu hcv
  change (if (2 : ℝ) ≤ W.e (φ hex.choose, φ hex.choose_spec.choose) ∧ W.e (φ hex.choose, φ
    hex.choose_spec.choose) ≤ (2.52 : ℝ)
    then W.e (φ hex.choose, φ hex.choose_spec.choose) else 2) = _
  have hval : W.e (φ hex.choose, φ hex.choose_spec.choose) = W.e (φ u, φ v) := by
    have : φ hex.choose = φ a ∧ φ hex.choose_spec.choose = φ b := ⟨congrArg φ hcu, congrArg φ hcv⟩
    rw [this.1, this.2, hev]
  rw [hval, ite_eq_left hb]

open Classical in
/-- Read the witness radial length at a relabeled vertex, using two outside the permitted range. -/
noncomputable def azYVal {L : fgraph ℕ} (W : AzimTauWitness L) (φ : ℕ → ℕ) (v : ℕ) : ℝ :=
  if (2 : ℝ) ≤ W.y (φ v) ∧ W.y (φ v) ≤ (2.52 : ℝ) then W.y (φ v) else 2

theorem azYVal_bounds {L : fgraph ℕ} (W : AzimTauWitness L) (φ : ℕ → ℕ) (v : ℕ) :
    (2 : ℝ) ≤ azYVal W φ v ∧ azYVal W φ v ≤ (2.52 : ℝ) := by
  unfold azYVal
  split_ifs with h
  · exact h
  · norm_num

/-- Interpret an indexed azimuth-certificate column as its real witness value. -/
noncomputable def azColVal {L : fgraph ℕ} (P : PeelState) (m : AzMeta)
    (H_faces : List (List (List ℕ))) (H_int : List (List ℕ))
    (W : AzimTauWitness L) (φ : ℕ → ℕ) (c : ℕ) : ℝ :=
  if c < m.nf then
    W.τ (faceOfFinal P L φ (P.finals.getD c []))
  else if c < m.khBase then
    ((H_faces.getD (c - m.nf) []).map W.τ).sum
  else if c < m.yBase then
    ((H_int.getD (c - m.khBase) []).length : ℝ)
  else if c < m.eBase then
    azYVal W φ (c - m.yBase)
  else if c < m.afBase then
    azEdgeVal W φ m.nv (c - m.eBase)
  else if c < m.rfBase then
    azDartValFrom W.a φ P.finals (c - m.afBase)
  else if c < m.ahBase then
    azDartValFrom W.r φ P.finals (c - m.rfBase)
  else if c < m.rhBase then
    azHoleValFrom W.a φ P.holes H_faces (c - m.ahBase)
  else
    azHoleValFrom W.r φ P.holes H_faces (c - m.rhBase)

theorem azMeta_eqs {maxFace : ℕ} {P : PeelState} :
    let m := azBuildMeta maxFace P
    m.nv = P.nv ∧ m.nf = P.finals.length ∧ m.nh = P.holes.length ∧
    m.ne = P.nv * (P.nv - 1) / 2 ∧
    m.nd = (P.finals.map List.length).sum ∧ m.nhv = (P.holes.map List.length).sum ∧
    m.khBase = m.nf + m.nh ∧ m.yBase = m.khBase + m.nh ∧
    m.eBase = m.yBase + m.nv ∧ m.afBase = m.eBase + m.ne ∧
    m.rfBase = m.afBase + m.nd ∧ m.ahBase = m.rfBase + m.nd ∧
    m.rhBase = m.ahBase + m.nhv ∧
    m.effMaxF = effSplitMaxFaceS7 maxFace (faceSqSum P.finals) ∧
    m.fOff.length = P.finals.length ∧ m.hOff.length = P.holes.length ∧
    (∀ (i : ℕ) (_ : i < P.finals.length) (hi' : i < m.fOff.length),
      m.fOff[i]'hi' = ((P.finals.take i).map List.length).sum) ∧
    (∀ (i : ℕ) (_ : i < P.holes.length) (hi' : i < m.hOff.length),
      m.hOff[i]'hi' = ((P.holes.take i).map List.length).sum) := by
  have hfo := azBuildOff_spec P.finals 0
  have hho := azBuildOff_spec P.holes 0
  have hnf : listLenAux P.finals 0 = P.finals.length := by simpa using listLenAux_az_eq P.finals 0
  have hnh : listLenAux P.holes 0 = P.holes.length := by simpa using listLenAux_az_eq P.holes 0
  refine ⟨rfl, hnf, hnh, rfl, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfo.2.1, hho.2.1,
    fun i hi hi' => by
      have hg := hfo.2.2 i hi hi'
      change (azBuildOff P.finals 0).2[i]'hi' = _
      rw [hg, Nat.zero_add],
    fun i hi hi' => by
      have hg := hho.2.2 i hi hi'
      change (azBuildOff P.holes 0).2[i]'hi' = _
      rw [hg, Nat.zero_add]⟩
  · have h1 : (azBuildMeta maxFace P).nd = (azBuildOff P.finals 0).1 := rfl
    rw [h1, hfo.1, Nat.zero_add]
  · have h1 : (azBuildMeta maxFace P).nhv = (azBuildOff P.holes 0).1 := rfl
    rw [h1, hho.1, Nat.zero_add]

/-! ## §3 `azClose*` Soundness -/

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl

theorem azCloseOne_sound {lo hi : ℕ} {hasHi : Bool} {dShift : ℕ} {xv : ℝ}
    (hlo : (lo : ℝ) ≤ (1000000 : ℝ) * xv)
    (hhi : hasHi = true → (1000000 : ℝ) * xv ≤ (hi : ℝ))
    {aP aN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → Bool}
    (hrun : azCloseOne lo hi hasHi dShift aP aN gp gn cont = true) :
    ∃ gp' gn', cont (aP / 2 ^ 64) (aN / 2 ^ 64) gp' gn' = true ∧
      ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) ≤
        ((dShift : ℝ) + ((azGet64 aN 0 : ℝ) - (azGet64 aP 0 : ℝ))) * ((1000000 : ℝ) * xv) := by
  unfold azCloseOne at hrun
  simp only [nat_add_eq, nat_mul_eq, nat_sub_eq] at hrun
  rw [← azGet64_zero aP, ← azGet64_zero aN, shiftRight_64, shiftRight_64] at hrun
  by_cases hle : azGet64 aP 0 ≤ azGet64 aN 0 + dShift
  · simp only [Nat.ble_eq.mpr hle, ↓reduceIte] at hrun
    refine ⟨gp + (azGet64 aN 0 + dShift - azGet64 aP 0) * lo, gn, hrun, ?_⟩
    have hsub : (((azGet64 aN 0 + dShift - azGet64 aP 0 : ℕ) : ℝ)) =
        (dShift : ℝ) + (azGet64 aN 0 : ℝ) - (azGet64 aP 0 : ℝ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have hnn : (0 : ℝ) ≤ (dShift : ℝ) + (azGet64 aN 0 : ℝ) - (azGet64 aP 0 : ℝ) := by
      rw [← hsub]; exact Nat.cast_nonneg _
    change ((gp + (azGet64 aN 0 + dShift - azGet64 aP 0) * lo : ℕ) : ℝ) - gn - (gp - gn) ≤ _
    push_cast; rw [hsub]; nlinarith [hlo, hnn]
  · have hb : Nat.ble (azGet64 aP 0) (azGet64 aN 0 + dShift) = false := by
      cases hh : Nat.ble (azGet64 aP 0) (azGet64 aN 0 + dShift)
      · rfl
      · exact absurd (Nat.ble_eq.mp hh) hle
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
    cases hh : hasHi with
    | false => rw [hh] at hrun; simp at hrun
    | true =>
      rw [hh] at hrun
      simp only [↓reduceIte] at hrun
      refine ⟨gp, gn + (azGet64 aP 0 - (azGet64 aN 0 + dShift)) * hi, hrun, ?_⟩
      have hgt : azGet64 aN 0 + dShift ≤ azGet64 aP 0 := by omega
      have hsub : (((azGet64 aP 0 - (azGet64 aN 0 + dShift) : ℕ) : ℝ)) =
          (azGet64 aP 0 : ℝ) - (azGet64 aN 0 : ℝ) - (dShift : ℝ) := by
        rw [Nat.cast_sub hgt]; push_cast; ring
      have hnn : (0 : ℝ) ≤ (azGet64 aP 0 : ℝ) - (azGet64 aN 0 : ℝ) - (dShift : ℝ) := by
        rw [← hsub]; exact Nat.cast_nonneg _
      change (gp : ℝ) - ((gn + (azGet64 aP 0 - (azGet64 aN 0 + dShift)) * hi : ℕ) : ℝ) - (gp - gn) ≤
        _
      push_cast; rw [hsub]; nlinarith [hhi hh, hnn]

theorem azCloseConst_sound {x : ℕ → ℝ} {lo hi : ℕ} {hasHi : Bool} {dShift : ℕ}
    (n base : ℕ)
    (hb : ∀ j < n, (lo : ℝ) ≤ (1000000 : ℝ) * x (base + j) ∧
      (hasHi = true → (1000000 : ℝ) * x (base + j) ≤ (hi : ℝ)))
    {aP aN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → Bool}
    (hrun : azCloseConst n lo hi hasHi dShift aP aN gp gn cont = true) :
    ∃ gp' gn', cont (aP / 2 ^ (64 * n)) (aN / 2 ^ (64 * n)) gp' gn' = true ∧
      ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) ≤
        (1000000 : ℝ) * ∑ j ∈ Finset.range n,
          ((dShift : ℝ) + ((azGet64 aN j : ℝ) - (azGet64 aP j : ℝ))) * x (base + j) := by
  induction n generalizing base aP aN gp gn with
  | zero => exact ⟨gp, gn, by simpa [azCloseConst] using hrun, by simp⟩
  | succ n ih =>
    unfold azCloseConst at hrun
    obtain ⟨hlo0, hhi0⟩ := hb 0 (by omega)
    rw [Nat.add_zero] at hlo0 hhi0
    obtain ⟨gp1, gn1, hc1, hle1⟩ := azCloseOne_sound hlo0 hhi0 hrun
    obtain ⟨gp2, gn2, hc2, hle2⟩ := ih (base + 1)
      (fun j hj => by
        have := hb (j + 1) (by omega)
        rwa [show base + (j + 1) = base + 1 + j by omega] at this) hc1
    have hdivP : aP / 2 ^ 64 / 2 ^ (64 * n) = aP / 2 ^ (64 * (n + 1)) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have hdivN : aN / 2 ^ 64 / 2 ^ (64 * n) = aN / 2 ^ (64 * (n + 1)) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [hdivP, hdivN] at hc2
    refine ⟨gp2, gn2, hc2, ?_⟩
    rw [Finset.sum_range_succ']
    have hsh : ∑ k ∈ Finset.range n, ((dShift : ℝ) + ((azGet64 (aN / 2 ^ 64) k : ℝ) - (azGet64 (aP /
      2 ^ 64) k : ℝ))) * x (base + 1 + k) =
        ∑ k ∈ Finset.range n, ((dShift : ℝ) + ((azGet64 aN (k + 1) : ℝ) - (azGet64 aP (k + 1) : ℝ)))
          * x (base + (k + 1)) :=
      Finset.sum_congr rfl fun k _ => by
        rw [azGet64_div_64, azGet64_div_64, show base + 1 + k = base + (k + 1) by omega]
    rw [hsh] at hle2; simp only [Nat.add_zero]; linarith

theorem azCloseTauF_sound {x : ℕ → ℝ} {dShift : ℕ}
    (fs : List (List ℕ)) (base : ℕ)
    (hb : ∀ (j : ℕ) (hj : j < fs.length),
      (azFaceLoSC (fs[j]'hj).length : ℝ) ≤ (1000000 : ℝ) * x (base + j) ∧
      (1000000 : ℝ) * x (base + j) ≤ (azTgtSC : ℝ))
    {aP aN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → Bool}
    (hrun : azCloseTauF dShift fs aP aN gp gn cont = true) :
    ∃ gp' gn', cont (aP / 2 ^ (64 * fs.length)) (aN / 2 ^ (64 * fs.length)) gp' gn' = true ∧
      ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) ≤
        (1000000 : ℝ) * ∑ j ∈ Finset.range fs.length,
          ((dShift : ℝ) + ((azGet64 aN j : ℝ) - (azGet64 aP j : ℝ))) * x (base + j) := by
  induction fs generalizing base aP aN gp gn with
  | nil => exact ⟨gp, gn, by simpa [azCloseTauF] using hrun, by simp⟩
  | cons f fs ih =>
    unfold azCloseTauF at hrun
    have hfl : listLenAux f 0 = f.length := by simpa using listLenAux_nat_eq f 0
    rw [hfl] at hrun
    obtain ⟨hlo0, hhi0⟩ := hb 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hlo0 hhi0
    obtain ⟨gp1, gn1, hc1, hle1⟩ := azCloseOne_sound hlo0 (fun _ => hhi0) hrun
    obtain ⟨gp2, gn2, hc2, hle2⟩ := ih (base + 1)
      (fun j hj => by
        have := hb (j + 1) (by simp; omega)
        simpa [show base + (j + 1) = base + 1 + j by omega] using this) hc1
    have hdivP : aP / 2 ^ 64 / 2 ^ (64 * fs.length) = aP / 2 ^ (64 * (f :: fs).length) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; simp only [List.length_cons]; congr 2; omega
    have hdivN : aN / 2 ^ 64 / 2 ^ (64 * fs.length) = aN / 2 ^ (64 * (f :: fs).length) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; simp only [List.length_cons]; congr 2; omega
    rw [hdivP, hdivN] at hc2
    refine ⟨gp2, gn2, hc2, ?_⟩
    simp only [List.length_cons]; rw [Finset.sum_range_succ']
    have hsh : ∑ k ∈ Finset.range fs.length, ((dShift : ℝ) + ((azGet64 (aN / 2 ^ 64) k : ℝ) -
      (azGet64 (aP / 2 ^ 64) k : ℝ))) * x (base + 1 + k) =
        ∑ k ∈ Finset.range fs.length, ((dShift : ℝ) + ((azGet64 aN (k + 1) : ℝ) - (azGet64 aP (k +
          1) : ℝ))) * x (base + (k + 1)) :=
      Finset.sum_congr rfl fun k _ => by
        rw [azGet64_div_64, azGet64_div_64, show base + 1 + k = base + (k + 1) by omega]
    rw [hsh] at hle2; simp only [Nat.add_zero]; linarith

theorem azCloseFaceDarts_sound {x : ℕ → ℝ} (isR : Bool)
    (fs : List (List ℕ)) (base : ℕ)
    (hb : ∀ (fi : ℕ) (hfi : fi < fs.length) (j : ℕ) (_ : j < (fs[fi]'hfi).length),
      let k := (fs[fi]'hfi).length
      let lo := if k = 3 then 852000 else 1150000
      let hi := if isR = true then (if k = 3 then 2226000 else 3693000)
                else (if k = 3 then 1893000 else 3141593)
      (lo : ℝ) ≤ (1000000 : ℝ) * x (base + ((fs.take fi).map List.length).sum + j) ∧
      (1000000 : ℝ) * x (base + ((fs.take fi).map List.length).sum + j) ≤ (hi : ℝ))
    {aP aN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → Bool}
    (hrun : azCloseFaceDarts isR fs aP aN gp gn cont = true) :
    let n := (fs.map List.length).sum
    ∃ gp' gn', cont (aP / 2 ^ (64 * n)) (aN / 2 ^ (64 * n)) gp' gn' = true ∧
      ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) ≤
        (1000000 : ℝ) * ∑ j ∈ Finset.range n,
          ((azGet64 aN j : ℝ) - (azGet64 aP j : ℝ)) * x (base + j) := by
  induction fs generalizing base aP aN gp gn with
  | nil => exact ⟨gp, gn, by simpa [azCloseFaceDarts] using hrun, by simp⟩
  | cons f fs ih =>
    unfold azCloseFaceDarts at hrun
    have hfl : listLenAux f 0 = f.length := by simpa using listLenAux_nat_eq f 0
    rw [hfl] at hrun
    have hb0 : ∀ j < f.length,
        ((if Nat.beq f.length 3 then 852000 else 1150000 : ℕ) : ℝ) ≤ (1000000 : ℝ) * x (base + j) ∧
        (true = true → (1000000 : ℝ) * x (base + j) ≤
          ((if isR then (if Nat.beq f.length 3 then 2226000 else 3693000)
            else (if Nat.beq f.length 3 then 1893000 else 3141593) : ℕ) : ℝ)) := by
      intro j hj
      have h0 := hb 0 (by simp) j (by simpa using hj)
      simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
        at h0
      refine ⟨?_, fun _ => ?_⟩
      · by_cases h3 : f.length = 3 <;> simp [h3] at h0 ⊢ <;> linarith [h0.1]
      · by_cases h3 : f.length = 3 <;> cases isR <;> simp [h3] at h0 ⊢ <;> linarith [h0.2]
    obtain ⟨gp1, gn1, hc1, hle1⟩ := azCloseConst_sound f.length base hb0 hrun
    obtain ⟨gp2, gn2, hc2, hle2⟩ := ih (base + f.length)
      (fun fi hfi j hj => by
        have := hb (fi + 1) (by simp; omega) j (by simpa using hj)
        simp only [List.getElem_cons_succ, List.take_succ_cons,
          List.map_cons, List.sum_cons] at this
        rwa [show base + (f.length + ((fs.take fi).map List.length).sum) + j =
          base + f.length + ((fs.take fi).map List.length).sum + j by omega] at this) hc1
    set n2 := (fs.map List.length).sum
    have hdivP : aP / 2 ^ (64 * f.length) / 2 ^ (64 * n2) = aP / 2 ^ (64 * (f.length + n2)) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have hdivN : aN / 2 ^ (64 * f.length) / 2 ^ (64 * n2) = aN / 2 ^ (64 * (f.length + n2)) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    simp only [List.map_cons, List.sum_cons]
    rw [hdivP, hdivN] at hc2
    refine ⟨gp2, gn2, hc2, ?_⟩
    rw [Finset.sum_range_add]
    have hsh : ∑ j ∈ Finset.range n2, ((azGet64 (aN / 2 ^ (64 * f.length)) j : ℝ) - (azGet64 (aP / 2
      ^ (64 * f.length)) j : ℝ)) * x (base + f.length + j) =
        ∑ j ∈ Finset.range n2, ((azGet64 aN (f.length + j) : ℝ) - (azGet64 aP (f.length + j) : ℝ)) *
          x (base + (f.length + j)) :=
      Finset.sum_congr rfl fun j _ => by
        have hp : azGet64 (aP / 2 ^ (64 * f.length)) j = azGet64 aP (f.length + j) := by
          unfold azGet64; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 3; omega
        have hn : azGet64 (aN / 2 ^ (64 * f.length)) j = azGet64 aN (f.length + j) := by
          unfold azGet64; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 3; omega
        rw [hp, hn, show base + f.length + j = base + (f.length + j) by omega]
    rw [hsh] at hle2; simp only [Nat.cast_zero, zero_add] at hle1; linarith

/-! ## §4 `azHoleDartSum` Bounds & Per-Hole Euler Disk Inequality -/

private theorem sum_subperm_le {α : Type*} {l₁ l₂ : List α} {f : α → ℝ}
    (hsub : l₁.Subperm l₂) (hnn : ∀ x ∈ l₂, 0 ≤ f x) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  obtain ⟨l', hl'p, hl's⟩ := hsub
  have hpe : (l₁.map f).sum = (l'.map f).sum := (hl'p.symm.map f).sum_eq
  rw [hpe]
  clear hl'p hpe l₁
  induction hl's with
  | slnil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx)), hnn a List.mem_cons_self]
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))]

theorem azHoleDartSum_bounds_t9 {L : fgraph ℕ} (ht9 : tame9aF L)
    (W : AzimTauWitness L) {H_faces : List (List (List ℕ))}
    (hperm_u : ∀ F ∈ H_faces.flatten, F ∈ L)
    (hnd_H : (H_faces.flatten.flatMap listPairs).Nodup)
    {j : ℕ} (hj : j < H_faces.length) {v : ℕ}
    (hvL : v ∈ vertsF L)
    (hcov : ∃ F ∈ H_faces[j]'hj, v ∈ F) :
    (0.852 : ℝ) ≤ azHoleDartSum W.a (H_faces[j]'hj) v ∧
    azHoleDartSum W.a (H_faces[j]'hj) v ≤ (6.283186 : ℝ) ∧
    (0.852 : ℝ) ≤ azHoleDartSum W.r (H_faces[j]'hj) v ∧
    azHoleDartSum W.r (H_faces[j]'hj) v ≤ (7.386 : ℝ) ∧
    (0.287515 : ℝ) * (W.y v - 2) ≤ azHoleDartSum W.r (H_faces[j]'hj) v - azHoleDartSum W.a
      (H_faces[j]'hj) v ∧
    azHoleDartSum W.r (H_faces[j]'hj) v - azHoleDartSum W.a (H_faces[j]'hj) v ≤ (2.120330 : ℝ) *
      (W.y v - 2) := by
  have hFsL : ∀ F ∈ H_faces[j]'hj, F ∈ L := fun F hF =>
    hperm_u F (List.mem_flatten.mpr ⟨H_faces[j]'hj, List.getElem_mem hj, hF⟩)
  have hd_in_L : ∀ d ∈ (H_faces[j]'hj).flatMap listPairs, ∃ F ∈ L, d ∈ listPairs F := by
    intro d hd; obtain ⟨F, hF, hdF⟩ := List.mem_flatMap.mp hd; exact ⟨F, hFsL F hF, hdF⟩
  have hnd_Hj : ((H_faces[j]'hj).flatMap listPairs).Nodup := by
    have hfl_p : H_faces.flatten.Perm (H_faces[j]'hj ++ (H_faces.eraseIdx j).flatten) := by
      have hsp := List.take_append_drop j H_faces
      have hdr : H_faces.drop j = H_faces[j]'hj :: H_faces.drop (j + 1) := List.drop_eq_getElem_cons
        hj
      rw [List.eraseIdx_eq_take_drop_succ, List.flatten_append]
      conv_lhs => rw [← hsp, hdr, List.flatten_append, List.flatten_cons]
      exact List.perm_append_comm.trans (by
        rw [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm)
    have hnp := (hfl_p.flatMap fun _ _ => List.Perm.refl _).nodup_iff.mp hnd_H
    rw [List.flatMap_append] at hnp
    exact (List.nodup_append.mp hnp).1
  have hsub_darts : (((H_faces[j]'hj).flatMap listPairs).filter (fun d => Nat.beq d.1 v)).Subperm
      ((L.flatMap listPairs).filter (fun d => Nat.beq d.1 v)) := by
    refine List.subperm_of_subset (hnd_Hj.filter _) fun d hd => ?_
    obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hd
    obtain ⟨F, hFL, hdF⟩ := hd_in_L d hd1
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨F, hFL, hdF⟩, hd2⟩
  have ha_nn_L : ∀ d ∈ (L.flatMap listPairs).filter (fun d => Nat.beq d.1 v), (0 : ℝ) ≤ W.a d := by
    intro d hd; obtain ⟨F, hFL, hdF⟩ := List.mem_flatMap.mp (List.mem_filter.mp hd).1
    linarith [(az_a_r_bounds W hFL (ht9 F hFL).1 hdF).1]
  have hr_nn_L : ∀ d ∈ (L.flatMap listPairs).filter (fun d => Nat.beq d.1 v), (0 : ℝ) ≤ W.r d := by
    intro d hd; obtain ⟨F, hFL, hdF⟩ := List.mem_flatMap.mp (List.mem_filter.mp hd).1
    linarith [(az_a_r_bounds W hFL (ht9 F hFL).1 hdF).2.1]
  have hc := pi_s0_bounds W.hs0_lo W.hs0_hi
  have hy := W.hy_bounds v hvL
  have hsum_a_le_2pi : azHoleDartSum W.a (H_faces[j]'hj) v ≤ 2 * Real.pi := by
    have h1 := sum_subperm_le hsub_darts ha_nn_L
    unfold azHoleDartSum; rwa [W.hsum_a v hvL] at h1
  have hsum_a_le : azHoleDartSum W.a (H_faces[j]'hj) v ≤ (6.283186 : ℝ) := by
    linarith [hsum_a_le_2pi, hc.2.1]
  have hsum_r_le : azHoleDartSum W.r (H_faces[j]'hj) v ≤ (7.386 : ℝ) := by
    have h1 := sum_subperm_le hsub_darts hr_nn_L
    unfold azHoleDartSum; rw [W.hsum_r v hvL] at h1
    have hmul : (50 / 13 : ℝ) * W.s0 * (W.y v - 2) ≤ (2.120330 : ℝ) * (0.52 : ℝ) := by
      nlinarith [hc.2.2.2.2.2.2.1, hy.1, hy.2]
    linarith [hc.2.1, hmul]
  obtain ⟨F₀, hF₀H, hvF₀⟩ := hcov
  obtain ⟨k, hk, hFk⟩ := List.mem_iff_getElem.mp hvF₀
  have hF₀L : F₀ ∈ L := hFsL F₀ hF₀H
  let d₀ : ℕ × ℕ := (F₀[k]'hk, F₀[(k + 1) % F₀.length]'(Nat.mod_lt _ (by omega)))
  have hd₀F : d₀ ∈ listPairs F₀ := by
    have heq : (listPairs F₀)[k]'(by rw [listPairs_length]; exact hk) = d₀ := listPairs_getElem hk
    rw [← heq]; exact List.getElem_mem _
  have hd₀_in : d₀ ∈ ((H_faces[j]'hj).flatMap listPairs).filter (fun d => Nat.beq d.1 v) :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨F₀, hF₀H, hd₀F⟩, Nat.beq_eq.mpr hFk⟩
  have hsingle : ∀ (fn : ℕ × ℕ → ℝ) (l : List (ℕ × ℕ)), d₀ ∈ l → (∀ d ∈ l, (0 : ℝ) ≤ fn d) →
      fn d₀ ≤ (l.map fn).sum := by
    intro fn l; induction l with
    | nil => intro h; cases h
    | cons a as ih =>
      intro hm hnn; simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · linarith [List.sum_nonneg (l := as.map fn) fun r hr => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact hnn x (List.mem_cons_of_mem _ hx)]
      · linarith [ih hm' (fun x hx => hnn x (List.mem_cons_of_mem _ hx)), hnn a List.mem_cons_self]
  have ha_ge : (0.852 : ℝ) ≤ azHoleDartSum W.a (H_faces[j]'hj) v :=
    le_trans (az_a_r_bounds W hF₀L (ht9 F₀ hF₀L).1 hd₀F).1
      (hsingle W.a _ hd₀_in fun d hd => ha_nn_L d (hsub_darts.subset hd))
  have hr_ge : (0.852 : ℝ) ≤ azHoleDartSum W.r (H_faces[j]'hj) v :=
    le_trans (az_a_r_bounds W hF₀L (ht9 F₀ hF₀L).1 hd₀F).2.1
      (hsingle W.r _ hd₀_in fun d hd => hr_nn_L d (hsub_darts.subset hd))
  set cval := (50 / 13 : ℝ) * W.s0 / (2 * Real.pi)
  have hr_eq_sum : azHoleDartSum W.r (H_faces[j]'hj) v =
      azHoleDartSum W.a (H_faces[j]'hj) v * (1 + cval * (W.y v - 2)) := by
    unfold azHoleDartSum
    have hmap : ∀ (ds : List (ℕ × ℕ)),
        (∀ d ∈ ds, W.r d = W.a d * (1 + cval * (W.y v - 2))) →
        (ds.map W.r).sum = (ds.map W.a).sum * (1 + cval * (W.y v - 2)) := by
      intro ds; induction ds with
      | nil => intros; simp
      | cons d ds ih =>
        intro hh; simp only [List.map_cons, List.sum_cons]
        rw [hh d List.mem_cons_self, ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))]; ring
    refine hmap _ fun d hd => ?_
    obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hd
    obtain ⟨F, hFL, hdF⟩ := hd_in_L d hd1
    have hd1_eq : d.1 = v := Nat.beq_eq.mp hd2
    have hreq := W.hr_eq F hFL d hdF
    rwa [hd1_eq] at hreq
  refine ⟨ha_ge, hsum_a_le, hr_ge, hsum_r_le, ?_, ?_⟩
  · have h1 : (0.337460 : ℝ) * (W.y v - 2) ≤ cval * (W.y v - 2) :=
      mul_le_mul_of_nonneg_right hc.2.2.2.2.2.2.2.1 (by linarith [hy.1])
    rw [hr_eq_sum]; nlinarith [ha_ge, h1]
  · have hpi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [hc.1]
    have hcn : 0 ≤ cval := by have := hc.2.2.2.2.2.2.2.1; linarith
    have hy0 : 0 ≤ W.y v - 2 := by linarith [hy.1]
    have h2pi_c : azHoleDartSum W.a (H_faces[j]'hj) v * cval ≤ (50 / 13 : ℝ) * W.s0 := by
      calc azHoleDartSum W.a (H_faces[j]'hj) v * cval
          ≤ (2 * Real.pi) * cval := mul_le_mul_of_nonneg_right hsum_a_le_2pi hcn
        _ = (50 / 13 : ℝ) * W.s0 := by simp only [cval]; field_simp
    rw [hr_eq_sum]; nlinarith [h2pi_c, hc.2.2.2.2.2.2.1, hy0]

theorem list_sum_filter_partition_real {α : Type*} (ls : List α) (vs : List ℕ) (p : α → ℕ) (f : α →
  ℝ)
    (hnd : vs.Nodup) (hcov : ∀ x ∈ ls, p x ∈ vs) :
    (ls.map f).sum = (vs.map fun u => ((ls.filter (fun x => Nat.beq (p x) u)).map f).sum).sum := by
  induction vs generalizing ls with
  | nil =>
    have hnil : ls = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by have := hcov x hx; simp
      at this
    simp [hnil]
  | cons v vs ih =>
    obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
    have hp := ((list_perm_filter_partition (fun x => Nat.beq (p x) v) ls).map f).sum_eq
    rw [List.map_append, List.sum_append] at hp
    rw [hp, List.map_cons, List.sum_cons]
    congr 1
    rw [ih (ls.filter (fun x => !Nat.beq (p x) v)) hvs_nd fun x hx => by
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (hcov x hx1) with hEq | hIn
      · rw [hEq, Nat.beq_refl] at hx2; cases hx2
      · exact hIn]
    congr 1; apply List.map_congr_left; intro u hu
    congr 1; rw [List.filter_filter]; congr 1
    refine List.filter_congr fun x _ => ?_
    apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq]
    constructor
    · rintro ⟨h1, _⟩; exact h1
    · intro h1; refine ⟨h1, ?_⟩
      rw [h1]
      cases hh : Nat.beq u v with
      | false => rfl
      | true => exact absurd (Nat.beq_eq.mp hh) fun he => hv_not (he ▸ hu)

theorem hole_euler_ineq {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L) (ht9 : tame9aF L)
    (W : AzimTauWitness L) {P : PeelState} {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hH_len : H_faces.length = P.holes.length)
    (hI_len : H_int.length = P.holes.length)
    (hH_perm : (unplacedFaces P φ L).Perm H_faces.flatten)
    (hI_nd : H_int.flatten.Nodup)
    (hI_disj : ∀ x ∈ H_int.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x)
    (hI_eul : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j <
        H_int.length),
      ((H_faces[j]'hj').map (fun F => F.length - 2)).sum =
        ((P.holes[j]'hj).length - 2) + 2 * (H_int[j]'hj'').length)
    (hH_vert : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j <
      H_int.length)
      (F : List ℕ), F ∈ H_faces[j]'hj' → ∀ x ∈ F, x ∈ (P.holes[j]'hj).map φ ∨ x ∈ H_int[j]'hj'')
    {hi : ℕ} (hhi : hi < P.holes.length) :
    let h := P.holes[hi]'hhi
    let Fs := H_faces[hi]'(by omega)
    let Is := H_int[hi]'(by omega)
    (0 : ℝ) - (((h.length - 2 : ℕ) : ℝ) * (3.692879 : ℝ)) ≤
      (Fs.map W.τ).sum - (h.map (fun u => azHoleDartSum W.r Fs (φ u))).sum +
        (1.102572 : ℝ) * (Is.length : ℝ) := by
  intro h Fs Is
  have hFsL : ∀ F ∈ Fs, F ∈ L := fun F hF =>
    (mem_unplacedFaces_iff.mp (hH_perm.symm.subset (List.mem_flatten.mpr ⟨Fs, List.getElem_mem (by
      omega), hF⟩))).1
  have hτ_sum : (Fs.map W.τ).sum =
      ((Fs.flatMap listPairs).map W.r).sum -
      (((Fs.map (fun F => F.length - 2)).sum : ℕ) : ℝ) * (Real.pi + W.s0) := by
    have haux : ∀ (l : List (List ℕ)), (∀ F ∈ l, F ∈ L) →
        (l.map W.τ).sum = ((l.flatMap listPairs).map W.r).sum -
          (((l.map (fun F => F.length - 2)).sum : ℕ) : ℝ) * (Real.pi + W.s0) := by
      intro l; induction l with
      | nil => intros; simp
      | cons F l ih =>
        intro hl
        have hFL := hl F List.mem_cons_self
        have hge2 : 2 ≤ F.length := by have := (ht9 F hFL).1; omega
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append]
        rw [W.hτ_eq F hFL, ih (fun G hG => hl G (List.mem_cons_of_mem _ hG)), Nat.cast_add,
          Nat.cast_sub hge2]
        push_cast; ring
    exact haux Fs hFsL
  have hh_nd : (h.map φ).Nodup := (hemb.holes_valid h (List.getElem_mem hhi)).2.1
  have hIs_nd : Is.Nodup := by
    have hpm : H_int.flatten.Perm (Is ++ (H_int.eraseIdx hi).flatten) := by
      have hsp := List.take_append_drop hi H_int
      have hdr : H_int.drop hi = Is :: H_int.drop (hi + 1) := List.drop_eq_getElem_cons (by omega)
      rw [List.eraseIdx_eq_take_drop_succ, List.flatten_append]
      conv_lhs => rw [← hsp, hdr, List.flatten_append, List.flatten_cons]
      exact List.perm_append_comm.trans (by
        rw [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm)
    exact (List.nodup_append.mp (hpm.nodup_iff.mp hI_nd)).1
  have hIs_in_flat : ∀ x ∈ Is, x ∈ H_int.flatten := fun x hx =>
    List.mem_flatten.mpr ⟨Is, List.getElem_mem (by omega), hx⟩
  have hv_nd : (h.map φ ++ Is).Nodup := by
    rw [List.nodup_append]
    refine ⟨hh_nd, hIs_nd, fun a ha b hb hab => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact (hI_disj b (hIs_in_flat b hb)).2 u (hemb.holes_verts h (List.getElem_mem hhi) u hu) hab
  have hcov_d : ∀ d ∈ Fs.flatMap listPairs, d.1 ∈ h.map φ ++ Is := by
    intro d hd; obtain ⟨F, hFFs, hdF⟩ := List.mem_flatMap.mp hd
    rcases hH_vert hi hhi (by omega) (by omega) F hFFs d.1 (List.of_mem_zip hdF).1 with hm | hi'
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ hi'
  have hr_part := list_sum_filter_partition_real (Fs.flatMap listPairs) (h.map φ ++ Is) Prod.fst W.r
    hv_nd hcov_d
  rw [List.map_append, List.sum_append, List.map_map] at hr_part
  have hIs_sum : (Is.length : ℝ) * (2 * Real.pi) ≤
      (Is.map fun x => (((Fs.flatMap listPairs).filter (fun d => Nat.beq d.1 x)).map W.r).sum).sum
        := by
    have hpt : ∀ x ∈ Is, 2 * Real.pi ≤ (((Fs.flatMap listPairs).filter (fun d => Nat.beq d.1 x)).map
      W.r).sum := by
      intro x hx
      have hxF := hI_disj x (hIs_in_flat x hx)
      have hnd_L : (L.flatMap listPairs).Nodup := hL.1
      have hnd_Fs : ((Fs.flatMap listPairs).filter (fun d => Nat.beq d.1 x)).Nodup := by
        have hpm_u := (perm_L_finals_unplaced hUniq hemb).trans (List.Perm.append_left _ hH_perm)
        have hsp : H_faces.flatten.Perm (Fs ++ (H_faces.eraseIdx hi).flatten) := by
          have h1 := List.take_append_drop hi H_faces
          have h2 : H_faces.drop hi = Fs :: H_faces.drop (hi + 1) := List.drop_eq_getElem_cons (by
            omega)
          rw [List.eraseIdx_eq_take_drop_succ, List.flatten_append]
          conv_lhs => rw [← h1, h2, List.flatten_append, List.flatten_cons]
          exact List.perm_append_comm.trans (by
            rw [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm)
        have hnd_H := (hpm_u.flatMap fun _ _ => List.Perm.refl _).nodup_iff.mp hnd_L
        rw [List.flatMap_append] at hnd_H
        have hnd_H3 := (hsp.flatMap fun _ _ => List.Perm.refl _).nodup_iff.mp (List.nodup_append.mp
          hnd_H).2.1
        rw [List.flatMap_append] at hnd_H3
        exact (List.nodup_append.mp hnd_H3).1.filter _
      have hperm_x : ((Fs.flatMap listPairs).filter (fun d => Nat.beq d.1 x)).Perm
          ((L.flatMap listPairs).filter (fun d => Nat.beq d.1 x)) := by
        refine (List.perm_ext_iff_of_nodup hnd_Fs (hnd_L.filter _)).mpr fun d => ?_
        simp only [List.mem_filter, Nat.beq_eq]
        constructor
        · rintro ⟨hd, hdx⟩
          obtain ⟨F, hFFs, hdF⟩ := List.mem_flatMap.mp hd
          exact ⟨List.mem_flatMap.mpr ⟨F, hFsL F hFFs, hdF⟩, hdx⟩
        · rintro ⟨hd, hdx⟩
          obtain ⟨F, hFL, hdF⟩ := List.mem_flatMap.mp hd
          have hx_in_F : x ∈ F := hdx ▸ (List.of_mem_zip hdF).1
          have hF_unp : F ∈ unplacedFaces P φ L := by
            refine mem_unplacedFaces_iff.mpr ⟨hFL, fun f hf hcf => ?_⟩
            obtain ⟨rn, hrn⟩ := hcf
            rw [hrn, List.mem_rotate] at hx_in_F
            obtain ⟨u, hu, hux⟩ := List.mem_map.mp hx_in_F
            exact hxF.2 u (hemb.finals_verts f hf u hu) hux
          obtain ⟨Fj, hFj, hFFj⟩ := List.mem_flatten.mp (hH_perm.subset hF_unp)
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hFj
          rcases hH_vert j (by omega) hj (by omega) F hFFj x hx_in_F with hmp | hIj
          · obtain ⟨u, hu, hux⟩ := List.mem_map.mp hmp
            exact absurd hux (hxF.2 u (hemb.holes_verts _ (List.getElem_mem (by omega)) u hu))
          · have hjeq : j = hi := by
              by_contra hne
              have hdisj_idx : ∀ (ls : List (List ℕ)) (a b : ℕ) (ha : a < ls.length) (hb : b <
                ls.length),
                  a ≠ b → ls.flatten.Nodup → ∀ y, y ∈ ls[a]'ha → y ∈ ls[b]'hb → False := by
                intro ls; induction ls with
                | nil => intro _ _ ha; simp at ha
                | cons l ls ih =>
                  intro a b ha hb hab hnd y hya hyb
                  simp only [List.flatten_cons, List.nodup_append] at hnd
                  cases a with
                  | zero =>
                    cases b with
                    | zero => exact hab rfl
                    | succ b' =>
                      exact hnd.2.2 y hya y (List.mem_flatten.mpr
                        ⟨ls[b']'(by simpa using hb), List.getElem_mem _, hyb⟩) rfl
                  | succ a' =>
                    cases b with
                    | zero =>
                      exact hnd.2.2 y hyb y (List.mem_flatten.mpr
                        ⟨ls[a']'(by simpa using ha), List.getElem_mem _, hya⟩) rfl
                    | succ b' =>
                      exact ih a' b' (by simpa using ha) (by simpa using hb) (by omega)
                        hnd.2.1 y hya hyb
              exact hdisj_idx H_int j hi (by omega) (by omega) hne hI_nd x hIj hx
            subst hjeq
            exact ⟨List.mem_flatMap.mpr ⟨F, hFFj, hdF⟩, hdx⟩
      rw [(hperm_x.map W.r).sum_eq, W.hsum_r x hxF.1]
      have hcx := W.hy_bounds x hxF.1
      have hcs := pi_s0_bounds W.hs0_lo W.hs0_hi
      nlinarith [hcx.1, hcs.2.2.2.2.2.1]
    have haux : ∀ (l : List ℕ), (∀ x ∈ l, 2 * Real.pi ≤ (((Fs.flatMap listPairs).filter (fun d =>
      Nat.beq d.1 x)).map W.r).sum) →
        (l.length : ℝ) * (2 * Real.pi) ≤ (l.map fun x => (((Fs.flatMap listPairs).filter (fun d =>
          Nat.beq d.1 x)).map W.r).sum).sum := by
      intro l; induction l with
      | nil => intros; simp
      | cons a as ih =>
        intro hh; simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add,
          Nat.cast_one]
        linarith [hh a List.mem_cons_self, ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))]
    exact haux Is hpt
  have heul_eq := hI_eul hi hhi (by omega) (by omega)
  have hc := pi_s0_bounds W.hs0_lo W.hs0_hi
  rw [hτ_sum, hr_part, heul_eq]
  change (0 : ℝ) - (((h.length - 2 : ℕ) : ℝ) * (3.692879 : ℝ)) ≤
    (h.map fun u => azHoleDartSum W.r Fs (φ u)).sum +
    (Is.map fun x => (((Fs.flatMap listPairs).filter (fun d => Nat.beq d.1 x)).map W.r).sum).sum -
    (((h.length - 2 + 2 * Is.length : ℕ) : ℝ)) * (Real.pi + W.s0) -
    (h.map fun u => azHoleDartSum W.r Fs (φ u)).sum +
    (1.102572 : ℝ) * (Is.length : ℝ)
  push_cast
  nlinarith [hIs_sum, hc.2.2.2.1, hc.2.2.2.2.1, Nat.cast_nonneg (α := ℝ) (h.length - 2),
    Nat.cast_nonneg (α := ℝ) Is.length]

/-! ## §5 Vertex Accumulation Monotonicity & Specs (`azAccumFinalsV`, `azAccumHolesV`) -/

private theorem azAddVertSlot_mono_other {v off : ℕ} {us : List ℕ} {j a t tOther : ℕ} {hit : Bool}
    {mult : ℕ} {cont : ℕ → ℕ → Bool → Bool}
    (hcont : ∀ a' t' hit', cont a' t' hit' = true → tOther < 2 ^ 64)
    (hrun : azAddFaceVertSlot v off j mult us a t hit cont = true) :
    tOther < 2 ^ 64 := by
  induction us generalizing j a t hit with
  | nil => exact hcont a t hit hrun
  | cons u us ih =>
    unfold azAddFaceVertSlot at hrun
    split_ifs at hrun <;> exact ih hrun

theorem azAccumFinalsV_mono (m : AzMeta) (mode v mult : ℕ) :
    ∀ (fs : List (List ℕ)) (offs : List ℕ) (fi aP aN tP tN gp gn : ℕ) (hit : Bool)
      (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool),
      (∀ aP' aN' tP' tN' gp' gn' hit', cont aP' aN' tP' tN' gp' gn' hit' = true → tP' < 2 ^ 64 ∧ tN'
        < 2 ^ 64) →
      azAccumFinalsV m mode v mult fs offs fi aP aN tP tN gp gn hit cont = true →
      tP < 2 ^ 64 ∧ tN < 2 ^ 64 := by
  intro fs; induction fs with
  | nil => intro _ _ aP aN tP tN gp gn hit cont hlt hr; exact hlt aP aN tP tN gp gn hit hr
  | cons f fs ih =>
    intro offs fi aP aN tP tN gp gn hit cont hlt hr
    cases offs with | nil => cases hr | cons off offs =>
      unfold azAccumFinalsV at hr
      simp only [nat_add_eq, nat_mul_eq] at hr
      split at hr
      · split at hr
        · have := ih offs (fi + 1) _ aN (tP + mult * azSC) tN gp gn true cont hlt hr; omega
        · exact ih offs (fi + 1) aP aN tP tN gp gn hit cont hlt hr
      · split at hr
        · split at hr
          · have := ih offs (fi + 1) _ aN (tP + mult * azSC) tN gp gn true cont hlt hr; omega
          · exact ih offs (fi + 1) aP aN tP tN gp gn hit cont hlt hr
        · split at hr
          · split at hr
            · have := ih offs (fi + 1) _ aN (tP + mult * azSC) tN gp gn true cont hlt hr; omega
            · exact ih offs (fi + 1) aP aN tP tN gp gn hit cont hlt hr
          · split at hr
            · exact ⟨(azAddFaceVertSlot_mono f 0 mult aP tP hit _ (fun a' t' h' hh => (ih offs (fi +
              1) a' aN t' tN gp gn h' cont hlt hh).1) hr).1,
                     azAddVertSlot_mono_other (fun a' t' h' hh => (ih offs (fi + 1) a' aN t' tN gp
                       gn h' cont hlt hh).2) hr⟩
            · split at hr
              · exact ⟨azAddVertSlot_mono_other (fun a' t' h' hh => (ih offs (fi + 1) aP a' tP t' gp
                gn h' cont hlt hh).1) hr,
                       (azAddFaceVertSlot_mono f 0 mult aN tN hit _ (fun a' t' h' hh => (ih offs (fi
                         + 1) aP a' tP t' gp gn h' cont hlt hh).2) hr).1⟩
              · split at hr
                · exact ⟨(azAddFaceVertSlot_mono f 0 mult aP tP hit _ (fun a' t' h' hh => (ih offs
                  (fi + 1) a' aN t' tN gp gn h' cont hlt hh).1) hr).1,
                         azAddVertSlot_mono_other (fun a' t' h' hh => (ih offs (fi + 1) a' aN t' tN
                           gp gn h' cont hlt hh).2) hr⟩
                · exact ⟨azAddVertSlot_mono_other (fun a' t' h' hh => (ih offs (fi + 1) aP a' tP t'
                  gp gn h' cont hlt hh).1) hr,
                         (azAddFaceVertSlot_mono f 0 mult aN tN hit _ (fun a' t' h' hh => (ih offs
                           (fi + 1) aP a' tP t' gp gn h' cont hlt hh).2) hr).1⟩

theorem azAccumHolesV_mono (m : AzMeta) (mode v mult : ℕ) :
    ∀ (hs : List (List ℕ)) (offs : List ℕ) (hi aP aN tP tN gp gn : ℕ) (hit : Bool)
      (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool),
      (∀ aP' aN' tP' tN' gp' gn' hit', cont aP' aN' tP' tN' gp' gn' hit' = true → tP' < 2 ^ 64 ∧ tN'
        < 2 ^ 64) →
      azAccumHolesV m mode v mult hs offs hi aP aN tP tN gp gn hit cont = true →
      tP < 2 ^ 64 ∧ tN < 2 ^ 64 := by
  intro hs; induction hs with
  | nil => intro _ _ aP aN tP tN gp gn hit cont hlt hr; exact hlt aP aN tP tN gp gn hit hr
  | cons h hs ih =>
    intro offs hi aP aN tP tN gp gn hit cont hlt hr
    cases offs with | nil => cases hr | cons off offs =>
      unfold azAccumHolesV at hr
      simp only [nat_add_eq, nat_mul_eq] at hr
      split at hr
      · split at hr
        · have := ih offs (hi + 1) _ aN (tP + mult * azSC) tN gp gn true cont hlt hr; omega
        · exact ih offs (hi + 1) aP aN tP tN gp gn hit cont hlt hr
      · split at hr
        · exact ⟨(azAddFaceVertSlot_mono h 0 mult aP tP hit _ (fun a' t' h' hh => (ih offs (hi + 1)
          a' aN t' tN gp gn h' cont hlt hh).1) hr).1,
                 azAddVertSlot_mono_other (fun a' t' h' hh => (ih offs (hi + 1) a' aN t' tN gp gn h'
                   cont hlt hh).2) hr⟩
        · split at hr
          · exact ⟨azAddVertSlot_mono_other (fun a' t' h' hh => (ih offs (hi + 1) aP a' tP t' gp gn
            h' cont hlt hh).1) hr,
                   (azAddFaceVertSlot_mono h 0 mult aN tN hit _ (fun a' t' h' hh => (ih offs (hi +
                     1) aP a' tP t' gp gn h' cont hlt hh).2) hr).1⟩
          · split at hr
            · exact ⟨(azAddFaceVertSlot_mono h 0 mult aP tP hit _ (fun a' t' h' hh => (ih offs (hi +
              1) a' aN t' tN gp gn h' cont hlt hh).1) hr).1,
                     azAddVertSlot_mono_other (fun a' t' h' hh => (ih offs (hi + 1) a' aN t' tN gp
                       gn h' cont hlt hh).2) hr⟩
            · exact ⟨azAddVertSlot_mono_other (fun a' t' h' hh => (ih offs (hi + 1) aP a' tP t' gp
              gn h' cont hlt hh).1) hr,
                     (azAddFaceVertSlot_mono h 0 mult aN tN hit _ (fun a' t' h' hh => (ih offs (hi +
                       1) aP a' tP t' gp gn h' cont hlt hh).2) hr).1⟩

private theorem beq_false_of_ne' {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hh : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.beq_eq.mp hh) h

theorem azAccumFinalsV_spec {N : ℕ} {x : ℕ → ℝ} (m : AzMeta) (mode v mult : ℕ) (hmode : mode ≤ 6) :
    ∀ (fs : List (List ℕ)) (offs : List ℕ) (fi : ℕ)
      (aP aN tP tN gp gn : ℕ) (hit : Bool) (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool),
      offs.length = fs.length →
      (mode = 0 ∨ mode = 1 → ∀ i (hi : i < fs.length) (hi' : i < offs.length), m.afBase +
        offs[i]'hi' + (fs[i]'hi).length ≤ N) →
      (mode = 2 ∨ mode = 3 → ∀ i (hi : i < fs.length) (hi' : i < offs.length), m.rfBase +
        offs[i]'hi' + (fs[i]'hi).length ≤ N) →
      (mode = 4 ∨ mode = 5 ∨ mode = 6 → fi + fs.length ≤ N) →
      AzSlots N aP tP → AzSlots N aN tN →
      (∀ aP' aN' tP' tN' gp' gn' hit', cont aP' aN' tP' tN' gp' gn' hit' = true → tP' < 2 ^ 64 ∧ tN'
        < 2 ^ 64) →
      (let pSum := ((fs.zip offs).zipIdx fi).map fun ((f, off), idx) =>
          if mode = 4 then (if natContains v f then x idx else 0)
          else if mode = 5 then (if f.length = 3 ∧ natContains v f then x idx else 0)
          else if mode = 6 then (if f.length ≤ 4 ∧ natContains v f then x idx else 0)
          else
            let base := if mode = 0 ∨ mode = 1 then m.afBase + off else m.rfBase + off
            (((f.zipIdx 0).filter (fun p => Nat.beq p.1 v)).map (fun p => x (base + p.2))).sum
        ∀ aP' aN' tP' tN' gp' gn' hit', cont aP' aN' tP' tN' gp' gn' hit' = true →
          AzSlots N aP' tP' → AzSlots N aN' tN' → gp' = gp → gn' = gn →
          (if mode = 1 ∨ mode = 3 then
            azDot N x aP' = azDot N x aP ∧
            azDot N x aN' = azDot N x aN + ((mult * azSC : ℕ) : ℝ) * pSum.sum
           else
            azDot N x aP' = azDot N x aP + ((mult * azSC : ℕ) : ℝ) * pSum.sum ∧
            azDot N x aN' = azDot N x aN) → False) →
      azAccumFinalsV m mode v mult fs offs fi aP aN tP tN gp gn hit cont = true → False := by
  intro fs; induction fs with
  | nil =>
    intro offs fi aP aN tP tN gp gn hit cont _ _ _ _ hP hN _ hcont hr
    exact hcont aP aN tP tN gp gn hit hr hP hN rfl rfl (by split_ifs <;> simp)
  | cons f fs ih =>
    intro offs fi aP aN tP tN gp gn hit cont hlen h01 h23 h456 hP hN hlt hcont hr
    cases offs with | nil => simp at hlen | cons off offs =>
      have hlen' : offs.length = fs.length := by simpa using hlen
      have hfl : listLenAux f 0 = f.length := by simpa using listLenAux_nat_eq f 0
      have h01' : mode = 0 ∨ mode = 1 → ∀ i (hi : i < fs.length) (hi' : i < offs.length), m.afBase +
        offs[i]'hi' + (fs[i]'hi).length ≤ N :=
        fun hm i hi hi' => h01 hm (i + 1) (by simp; omega) (by simp; omega)
      have h23' : mode = 2 ∨ mode = 3 → ∀ i (hi : i < fs.length) (hi' : i < offs.length), m.rfBase +
        offs[i]'hi' + (fs[i]'hi).length ≤ N :=
        fun hm i hi hi' => h23 hm (i + 1) (by simp; omega) (by simp; omega)
      have h456' : mode = 4 ∨ mode = 5 ∨ mode = 6 → fi + 1 + fs.length ≤ N :=
        fun hm => by have := h456 hm; simp only [List.length_cons] at this; omega
      unfold azAccumFinalsV at hr
      simp only [nat_add_eq, nat_mul_eq] at hr
      have hcases : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 ∨ mode = 5 ∨ mode = 6 := by
        omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [show Nat.beq 0 4 = false by decide, show Nat.beq 0 5 = false by decide,
          show Nat.beq 0 6 = false by decide, show Nat.beq 0 0 = true by decide,
          Bool.false_eq_true, ↓reduceIte] at hr
        exact azAddFaceVertSlot_spec (x := x) f 0 mult aP tP hit _
          (by have := h01 (Or.inl rfl) 0 (by simp) (by simp); simpa using this) hP
          (fun a' t' h' hh => (azAccumFinalsV_mono m 0 v mult fs offs (fi + 1) a' aN t' tN gp gn h'
            cont hlt hh).1)
          (fun a1 t1 h1 hh hP1 hd1 _ =>
            ih offs (fi + 1) a1 aN t1 tN gp gn h1 cont hlen' h01' h23' h456' hP1 hN hlt
              (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
                hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                  simp only [show ¬(0 = 1 ∨ 0 = 3) by decide, ↓reduceIte] at hds ⊢
                  refine ⟨?_, hds.2⟩; rw [hds.1, hd1]
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
                    show ¬(0 = 4) by decide, show ¬(0 = 5) by decide, show ¬(0 = 6) by decide,
                    true_or, ↓reduceIte]; ring)) hh) hr
      · simp only [show Nat.beq 1 4 = false by decide, show Nat.beq 1 5 = false by decide,
          show Nat.beq 1 6 = false by decide, show Nat.beq 1 0 = false by decide,
          show Nat.beq 1 1 = true by decide, Bool.false_eq_true, ↓reduceIte] at hr
        exact azAddFaceVertSlot_spec (x := x) f 0 mult aN tN hit _
          (by have := h01 (Or.inr rfl) 0 (by simp) (by simp); simpa using this) hN
          (fun a' t' h' hh => (azAccumFinalsV_mono m 1 v mult fs offs (fi + 1) aP a' tP t' gp gn h'
            cont hlt hh).2)
          (fun a1 t1 h1 hh hN1 hd1 _ =>
            ih offs (fi + 1) aP a1 tP t1 gp gn h1 cont hlen' h01' h23' h456' hP hN1 hlt
              (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
                hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                  refine ⟨hds.1, ?_⟩; rw [hds.2, hd1]
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
                    show ¬(1 = 4) by decide, show ¬(1 = 5) by decide, show ¬(1 = 6) by decide,
                    or_true, ↓reduceIte]; ring)) hh) hr
      · simp only [show Nat.beq 2 4 = false by decide, show Nat.beq 2 5 = false by decide,
          show Nat.beq 2 6 = false by decide, show Nat.beq 2 0 = false by decide,
          show Nat.beq 2 1 = false by decide, show Nat.beq 2 2 = true by decide,
          Bool.false_eq_true, ↓reduceIte] at hr
        exact azAddFaceVertSlot_spec (x := x) f 0 mult aP tP hit _
          (by have := h23 (Or.inl rfl) 0 (by simp) (by simp); simpa using this) hP
          (fun a' t' h' hh => (azAccumFinalsV_mono m 2 v mult fs offs (fi + 1) a' aN t' tN gp gn h'
            cont hlt hh).1)
          (fun a1 t1 h1 hh hP1 hd1 _ =>
            ih offs (fi + 1) a1 aN t1 tN gp gn h1 cont hlen' h01' h23' h456' hP1 hN hlt
              (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
                hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                  simp only [show ¬(2 = 1 ∨ 2 = 3) by decide, ↓reduceIte] at hds ⊢
                  refine ⟨?_, hds.2⟩; rw [hds.1, hd1]
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
                    show ¬(2 = 4) by decide, show ¬(2 = 5) by decide, show ¬(2 = 6) by decide,
                    show ¬(2 = 0 ∨ 2 = 1) by decide, ↓reduceIte]; ring)) hh) hr
      · simp only [show Nat.beq 3 4 = false by decide, show Nat.beq 3 5 = false by decide,
          show Nat.beq 3 6 = false by decide, show Nat.beq 3 0 = false by decide,
          show Nat.beq 3 1 = false by decide, show Nat.beq 3 2 = false by decide,
          Bool.false_eq_true, ↓reduceIte] at hr
        exact azAddFaceVertSlot_spec (x := x) f 0 mult aN tN hit _
          (by have := h23 (Or.inr rfl) 0 (by simp) (by simp); simpa using this) hN
          (fun a' t' h' hh => (azAccumFinalsV_mono m 3 v mult fs offs (fi + 1) aP a' tP t' gp gn h'
            cont hlt hh).2)
          (fun a1 t1 h1 hh hN1 hd1 _ =>
            ih offs (fi + 1) aP a1 tP t1 gp gn h1 cont hlen' h01' h23' h456' hP hN1 hlt
              (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
                hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                  refine ⟨hds.1, ?_⟩; rw [hds.2, hd1]
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
                    show ¬(3 = 4) by decide, show ¬(3 = 5) by decide, show ¬(3 = 6) by decide,
                    show ¬(3 = 0 ∨ 3 = 1) by decide, ↓reduceIte]; ring)) hh) hr
      · simp only [show Nat.beq 4 4 = true by decide, ↓reduceIte] at hr
        by_cases hc : natContains v f = true
        · simp only [hc, ↓reduceIte] at hr
          have hstep : tP + mult * azSC < 2 ^ 64 :=
            (azAccumFinalsV_mono m 4 v mult fs offs (fi + 1) (azAddSlot aP tP fi (mult * azSC)).1 aN
              (azAddSlot aP tP fi (mult * azSC)).2 tN gp gn true cont hlt hr).1
          obtain ⟨hP1, hd1⟩ := azSlots_add (col := fi) (x := x) hP (by
            have := h456 (Or.inl rfl)
            simp only [List.length_cons] at this
            omega) hstep
          exact ih offs (fi + 1) _ aN _ tN gp gn true cont hlen' h01' h23' h456' hP1 hN hlt
            (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
              hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                simp only [show ¬(4 = 1 ∨ 4 = 3) by decide, ↓reduceIte] at hds ⊢
                refine ⟨?_, hds.2⟩; rw [hds.1, hd1]
                simp only [List.zip_cons_cons, List.zipIdx_cons, hc, ↓reduceIte, List.map_cons,
                  List.sum_cons]; ring)) hr
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr
          exact ih offs (fi + 1) aP aN tP tN gp gn hit cont hlen' h01' h23' h456' hP hN hlt
            (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
              hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                simp only [show ¬(4 = 1 ∨ 4 = 3) by decide, ↓reduceIte] at hds ⊢
                refine ⟨?_, hds.2⟩; rw [hds.1]; simp [List.zip_cons_cons, List.zipIdx_cons, hc])) hr
      · simp only [show Nat.beq 5 4 = false by decide, show Nat.beq 5 5 = true by decide,
          Bool.false_eq_true, ↓reduceIte, hfl] at hr
        by_cases hc : (Nat.beq f.length 3 && natContains v f) = true
        · simp only [hc, ↓reduceIte] at hr
          have hstep : tP + mult * azSC < 2 ^ 64 :=
            (azAccumFinalsV_mono m 5 v mult fs offs (fi + 1) (azAddSlot aP tP fi (mult * azSC)).1 aN
              (azAddSlot aP tP fi (mult * azSC)).2 tN gp gn true cont hlt hr).1
          obtain ⟨hP1, hd1⟩ := azSlots_add (col := fi) (x := x) hP (by
            have := h456 (Or.inr (Or.inl rfl))
            simp only [List.length_cons] at this
            omega) hstep
          have hcb : f.length = 3 ∧ natContains v f = true := by simpa [Nat.beq_eq] using hc
          exact ih offs (fi + 1) _ aN _ tN gp gn true cont hlen' h01' h23' h456' hP1 hN hlt
            (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
              hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                simp only [show ¬(5 = 1 ∨ 5 = 3) by decide, ↓reduceIte] at hds ⊢
                refine ⟨?_, hds.2⟩; rw [hds.1, hd1]
                simp only [List.zip_cons_cons, List.zipIdx_cons, hcb, and_self, ↓reduceIte,
                  show ¬(5 = 4) by decide, List.map_cons, List.sum_cons]; ring)) hr
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr
          have hcb : ¬(f.length = 3 ∧ natContains v f = true) := fun ⟨a, b⟩ => hc (by simp [a, b])
          exact ih offs (fi + 1) aP aN tP tN gp gn hit cont hlen' h01' h23' h456' hP hN hlt
            (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
              hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                simp only [show ¬(5 = 1 ∨ 5 = 3) by decide, ↓reduceIte] at hds ⊢
                refine ⟨?_, hds.2⟩; rw [hds.1]; simp [List.zip_cons_cons, List.zipIdx_cons, hcb]))
                  hr
      · simp only [show Nat.beq 6 4 = false by decide, show Nat.beq 6 5 = false by decide,
          show Nat.beq 6 6 = true by decide, Bool.false_eq_true, ↓reduceIte, hfl] at hr
        by_cases hc : (Nat.ble f.length 4 && natContains v f) = true
        · simp only [hc, ↓reduceIte] at hr
          have hstep : tP + mult * azSC < 2 ^ 64 :=
            (azAccumFinalsV_mono m 6 v mult fs offs (fi + 1) (azAddSlot aP tP fi (mult * azSC)).1 aN
              (azAddSlot aP tP fi (mult * azSC)).2 tN gp gn true cont hlt hr).1
          obtain ⟨hP1, hd1⟩ := azSlots_add (col := fi) (x := x) hP (by
            have := h456 (Or.inr (Or.inr rfl))
            simp only [List.length_cons] at this
            omega) hstep
          have hcb : f.length ≤ 4 ∧ natContains v f = true := by simpa [Nat.ble_eq] using hc
          exact ih offs (fi + 1) _ aN _ tN gp gn true cont hlen' h01' h23' h456' hP1 hN hlt
            (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
              hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                simp only [show ¬(6 = 1 ∨ 6 = 3) by decide, ↓reduceIte] at hds ⊢
                refine ⟨?_, hds.2⟩; rw [hds.1, hd1]
                simp only [List.zip_cons_cons, List.zipIdx_cons, hcb, and_self, ↓reduceIte,
                  show ¬(6 = 4) by decide, show ¬(6 = 5) by decide, List.map_cons, List.sum_cons];
                    ring)) hr
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr
          have hcb : ¬(f.length ≤ 4 ∧ natContains v f = true) := fun ⟨a, b⟩ => hc (by simp
            [Nat.ble_eq, a, b])
          exact ih offs (fi + 1) aP aN tP tN gp gn hit cont hlen' h01' h23' h456' hP hN hlt
            (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
              hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                simp only [show ¬(6 = 1 ∨ 6 = 3) by decide, ↓reduceIte] at hds ⊢
                refine ⟨?_, hds.2⟩; rw [hds.1]; simp [List.zip_cons_cons, List.zipIdx_cons, hcb]))
                  hr

theorem azAccumHolesV_spec {N : ℕ} {x : ℕ → ℝ} (m : AzMeta) (mode v mult : ℕ) (hmode : mode ≤ 4) :
    ∀ (hs : List (List ℕ)) (offs : List ℕ) (hi : ℕ)
      (aP aN tP tN gp gn : ℕ) (hit : Bool) (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool),
      offs.length = hs.length →
      (mode = 0 ∨ mode = 1 → ∀ i (hi : i < hs.length) (hi' : i < offs.length), m.ahBase +
        offs[i]'hi' + (hs[i]'hi).length ≤ N) →
      (mode = 2 ∨ mode = 3 → ∀ i (hi : i < hs.length) (hi' : i < offs.length), m.rhBase +
        offs[i]'hi' + (hs[i]'hi).length ≤ N) →
      (mode = 4 → m.nf + hi + hs.length ≤ N) →
      AzSlots N aP tP → AzSlots N aN tN →
      (∀ aP' aN' tP' tN' gp' gn' hit', cont aP' aN' tP' tN' gp' gn' hit' = true → tP' < 2 ^ 64 ∧ tN'
        < 2 ^ 64) →
      (let pSum := ((hs.zip offs).zipIdx hi).map fun ((h, off), idx) =>
          if mode = 4 then (if natContains v h then x (m.nf + idx) else 0)
          else
            let base := if mode = 0 ∨ mode = 1 then m.ahBase + off else m.rhBase + off
            (((h.zipIdx 0).filter (fun p => Nat.beq p.1 v)).map (fun p => x (base + p.2))).sum
        ∀ aP' aN' tP' tN' gp' gn' hit', cont aP' aN' tP' tN' gp' gn' hit' = true →
          AzSlots N aP' tP' → AzSlots N aN' tN' → gp' = gp → gn' = gn →
          (if mode = 1 ∨ mode = 3 then
            azDot N x aP' = azDot N x aP ∧
            azDot N x aN' = azDot N x aN + ((mult * azSC : ℕ) : ℝ) * pSum.sum
           else
            azDot N x aP' = azDot N x aP + ((mult * azSC : ℕ) : ℝ) * pSum.sum ∧
            azDot N x aN' = azDot N x aN) → False) →
      azAccumHolesV m mode v mult hs offs hi aP aN tP tN gp gn hit cont = true → False := by
  intro hs; induction hs with
  | nil =>
    intro offs hi aP aN tP tN gp gn hit cont _ _ _ _ hP hN _ hcont hr
    exact hcont aP aN tP tN gp gn hit hr hP hN rfl rfl (by split_ifs <;> simp)
  | cons h hs ih =>
    intro offs hi aP aN tP tN gp gn hit cont hlen h01 h23 h4 hP hN hlt hcont hr
    cases offs with | nil => simp at hlen | cons off offs =>
      have hlen' : offs.length = hs.length := by simpa using hlen
      have h01' : mode = 0 ∨ mode = 1 → ∀ i (hi : i < hs.length) (hi' : i < offs.length), m.ahBase +
        offs[i]'hi' + (hs[i]'hi).length ≤ N :=
        fun hm i hi hi' => h01 hm (i + 1) (by simp; omega) (by simp; omega)
      have h23' : mode = 2 ∨ mode = 3 → ∀ i (hi : i < hs.length) (hi' : i < offs.length), m.rhBase +
        offs[i]'hi' + (hs[i]'hi).length ≤ N :=
        fun hm i hi hi' => h23 hm (i + 1) (by simp; omega) (by simp; omega)
      have h4' : mode = 4 → m.nf + (hi + 1) + hs.length ≤ N :=
        fun hm => by have := h4 hm; simp only [List.length_cons] at this; omega
      unfold azAccumHolesV at hr
      simp only [nat_add_eq, nat_mul_eq] at hr
      have hcases : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · simp only [show Nat.beq 0 4 = false by decide, show Nat.beq 0 0 = true by decide,
          Bool.false_eq_true, ↓reduceIte] at hr
        exact azAddFaceVertSlot_spec (x := x) h 0 mult aP tP hit _
          (by have := h01 (Or.inl rfl) 0 (by simp) (by simp); simpa using this) hP
          (fun a' t' h' hh => (azAccumHolesV_mono m 0 v mult hs offs (hi + 1) a' aN t' tN gp gn h'
            cont hlt hh).1)
          (fun a1 t1 h1 hh hP1 hd1 _ =>
            ih offs (hi + 1) a1 aN t1 tN gp gn h1 cont hlen' h01' h23' h4' hP1 hN hlt
              (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
                hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                  simp only [show ¬(0 = 1 ∨ 0 = 3) by decide, ↓reduceIte] at hds ⊢
                  refine ⟨?_, hds.2⟩; rw [hds.1, hd1]
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
                    show ¬(0 = 4) by decide, true_or, ↓reduceIte]; ring)) hh) hr
      · simp only [show Nat.beq 1 4 = false by decide, show Nat.beq 1 0 = false by decide,
          show Nat.beq 1 1 = true by decide, Bool.false_eq_true, ↓reduceIte] at hr
        exact azAddFaceVertSlot_spec (x := x) h 0 mult aN tN hit _
          (by have := h01 (Or.inr rfl) 0 (by simp) (by simp); simpa using this) hN
          (fun a' t' h' hh => (azAccumHolesV_mono m 1 v mult hs offs (hi + 1) aP a' tP t' gp gn h'
            cont hlt hh).2)
          (fun a1 t1 h1 hh hN1 hd1 _ =>
            ih offs (hi + 1) aP a1 tP t1 gp gn h1 cont hlen' h01' h23' h4' hP hN1 hlt
              (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
                hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                  refine ⟨hds.1, ?_⟩; rw [hds.2, hd1]
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
                    show ¬(1 = 4) by decide, or_true, ↓reduceIte]; ring)) hh) hr
      · simp only [show Nat.beq 2 4 = false by decide, show Nat.beq 2 0 = false by decide,
          show Nat.beq 2 1 = false by decide, show Nat.beq 2 2 = true by decide,
          Bool.false_eq_true, ↓reduceIte] at hr
        exact azAddFaceVertSlot_spec (x := x) h 0 mult aP tP hit _
          (by have := h23 (Or.inl rfl) 0 (by simp) (by simp); simpa using this) hP
          (fun a' t' h' hh => (azAccumHolesV_mono m 2 v mult hs offs (hi + 1) a' aN t' tN gp gn h'
            cont hlt hh).1)
          (fun a1 t1 h1 hh hP1 hd1 _ =>
            ih offs (hi + 1) a1 aN t1 tN gp gn h1 cont hlen' h01' h23' h4' hP1 hN hlt
              (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
                hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                  simp only [show ¬(2 = 1 ∨ 2 = 3) by decide, ↓reduceIte] at hds ⊢
                  refine ⟨?_, hds.2⟩; rw [hds.1, hd1]
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
                    show ¬(2 = 4) by decide, show ¬(2 = 0 ∨ 2 = 1) by decide, ↓reduceIte]; ring))
                      hh) hr
      · simp only [show Nat.beq 3 4 = false by decide, show Nat.beq 3 0 = false by decide,
          show Nat.beq 3 1 = false by decide, show Nat.beq 3 2 = false by decide,
          Bool.false_eq_true, ↓reduceIte] at hr
        exact azAddFaceVertSlot_spec (x := x) h 0 mult aN tN hit _
          (by have := h23 (Or.inr rfl) 0 (by simp) (by simp); simpa using this) hN
          (fun a' t' h' hh => (azAccumHolesV_mono m 3 v mult hs offs (hi + 1) aP a' tP t' gp gn h'
            cont hlt hh).2)
          (fun a1 t1 h1 hh hN1 hd1 _ =>
            ih offs (hi + 1) aP a1 tP t1 gp gn h1 cont hlen' h01' h23' h4' hP hN1 hlt
              (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
                hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                  refine ⟨hds.1, ?_⟩; rw [hds.2, hd1]
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
                    show ¬(3 = 4) by decide, show ¬(3 = 0 ∨ 3 = 1) by decide, ↓reduceIte]; ring))
                      hh) hr
      · simp only [show Nat.beq 4 4 = true by decide, ↓reduceIte] at hr
        by_cases hc : natContains v h = true
        · simp only [hc, ↓reduceIte] at hr
          have hstep : tP + mult * azSC < 2 ^ 64 :=
            (azAccumHolesV_mono m 4 v mult hs offs (hi + 1) (azAddSlot aP tP (m.nf + hi) (mult *
              azSC)).1 aN
              (azAddSlot aP tP (m.nf + hi) (mult * azSC)).2 tN gp gn true cont hlt hr).1
          obtain ⟨hP1, hd1⟩ := azSlots_add (col := m.nf + hi) (x := x) hP (by
            have := h4 rfl
            simp only [List.length_cons] at this
            omega) hstep
          exact ih offs (hi + 1) _ aN _ tN gp gn true cont hlen' h01' h23' h4' hP1 hN hlt
            (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
              hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                simp only [show ¬(4 = 1 ∨ 4 = 3) by decide, ↓reduceIte] at hds ⊢
                refine ⟨?_, hds.2⟩; rw [hds.1, hd1]
                simp only [List.zip_cons_cons, List.zipIdx_cons, hc, ↓reduceIte, List.map_cons,
                  List.sum_cons]; ring)) hr
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr
          exact ih offs (hi + 1) aP aN tP tN gp gn hit cont hlen' h01' h23' h4' hP hN hlt
            (fun aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn hds =>
              hcont aP' aN' tP' tN' gp' gn' hit' hcc hP' hN' hgp hgn (by
                simp only [show ¬(4 = 1 ∨ 4 = 3) by decide, ↓reduceIte] at hds ⊢
                refine ⟨?_, hds.2⟩; rw [hds.1]; simp [List.zip_cons_cons, List.zipIdx_cons, hc])) hr

end Kepler.Graphs.StaticCert
