/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegCalc

/-!
# Iteration of register programs

Register-computable functions are closed under bounded iteration of a
register-computable step, provided the iterates stay polynomially bounded
(Holzer, Lemma 7).
-/

@[expose] public section



namespace Agafonov.Holzer

theorem snoc_inj_of {r M : ℕ} {A : Fin r → Fin M} (hA : Function.Injective A)
    (x : Fin M) (hx : ∀ j, A j ≠ x) :
    Function.Injective (Fin.snoc (α := fun _ => Fin M) A x) := by
  intro u v h
  induction u using Fin.lastCases with
  | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h.symm (hx v)
  | cast u =>
      induction v using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h (hx u)
      | cast v =>
          simp only [Fin.snoc_castSucc] at h
          rw [hA h]

theorem rCap_snoc_le' {r : ℕ} (a : Fin r → ℕ) (t z E dt : ℕ) (hE : 1 ≤ E)
    (hz : z < rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) ^ E) :
    rCap (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) dt ≤
      rCap (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) ((E + 1) * (dt + 1)) := by
  have hN := rBase_ge a
  obtain ⟨X, hX⟩ : ∃ X, X = rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) :=
    ⟨_, rfl⟩
  rw [← hX] at hz
  have hXe : X = rBase a + t + 1 := by rw [hX, rBase_snoc]
  have hX3 : 3 ≤ X := by omega
  have hb : rBase (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) ≤ X ^ (E + 1) := by
    rw [rBase_snoc]
    have h1 : X ≤ X ^ E := by
      calc X = X ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hE
    have h2 : X ^ (E + 1) = X * X ^ E := by rw [pow_succ]; ring
    have h3 : 3 * X ^ E ≤ X * X ^ E := Nat.mul_le_mul_right _ hX3
    omega
  unfold rCap
  rw [← hX]
  calc rBase (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) ^ (dt + 1)
      ≤ (X ^ (E + 1)) ^ (dt + 1) := Nat.pow_le_pow_left hb _
    _ = X ^ ((E + 1) * (dt + 1)) := by rw [← pow_mul]
    _ ≤ X ^ ((E + 1) * (dt + 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem rCap_le_snoc {r : ℕ} (a : Fin r → ℕ) (t d : ℕ) :
    rCap a d ≤ rCap (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) d := by
  unfold rCap
  apply Nat.pow_le_pow_left
  rw [rBase_snoc]
  omega

/-- Register-computable functions are closed under bounded iteration. -/
theorem RegComp.iter {r : ℕ} {step : (Fin r → ℕ) → ℕ → ℕ} {c0 : (Fin r → ℕ) → ℕ}
    (hs : RegComp (r + 1) (fun y => step (Fin.init y) (y (Fin.last r))))
    (h0 : RegComp r c0) (E : ℕ) (hE : 1 ≤ E)
    (hbd : ∀ (a : Fin r → ℕ) (t i : ℕ), i ≤ t →
      (step a)^[i] (c0 a) <
        rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) ^ E) :
    RegComp (r + 1) (fun y => (step (Fin.init y))^[y (Fin.last r)] (c0 (Fin.init y))) := by
  classical
  obtain ⟨Pb⟩ := h0
  obtain ⟨Pt⟩ := hs
  obtain ⟨M, A, N, ρb, ρt, hA, hN, hρb, hρt, hAN, hNb, hNt, hAb, hAt⟩ :=
    rSearchLayout r Pb.m Pt.m
  have hne : ∀ x y : Fin 5, x ≠ y → N x ≠ N y := fun x y h => hN.ne h
  let srcs : Fin (r + 1) → Fin M := Fin.snoc (α := fun _ => Fin M) A (N 1)
  have hsrc : ∀ i l, srcs i ≠ ρt l := by
    intro i l
    induction i using Fin.lastCases with
    | last => simpa [srcs] using hNt 1 l
    | cast j => simpa [srcs] using hAt j l
  let ι : Fin (r + 1) → Fin M := Fin.snoc (α := fun _ => Fin M) A (N 0)
  have hι : Function.Injective ι := snoc_inj_of hA (N 0) (fun j => hAN j 0)
  let body : RCmd M := .seq (Pt.call ρt srcs (N 4)) (.seq (.copy (N 1) (N 4)) (.inc (N 2)))
  let prog : RCmd M := .seq (Pb.call ρb A (N 1))
    (.seq (.clear (N 2)) (.repeatWhile (.lt (N 2) (N 0)) body))
  let dd : ℕ := (E + 1) * (Pt.d + 1) + Pb.d
  refine ⟨⟨M, prog, ι, N 1, dd, hι, ?_⟩⟩
  intro y C hC st hlt hargs
  obtain ⟨a, t, rfl⟩ : ∃ (a : Fin r → ℕ) (t : ℕ),
      y = Fin.snoc (α := fun _ => ℕ) a t :=
    ⟨Fin.init y, y (Fin.last r), (Fin.snoc_init_self y).symm⟩
  simp only [Fin.init_snoc, Fin.snoc_last]
  have hNa := rBase_ge a
  have hBs : rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) = rBase a + t + 1 :=
    rBase_snoc a t
  have hBC : rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) ≤ C :=
    le_trans (rBase_le_rCap _ dd) hC
  have htC : t + 1 < C := by omega
  have hCb : rCap a Pb.d ≤ C :=
    le_trans (le_trans (rCap_le_snoc a t Pb.d) (rCap_mono _ (by omega))) hC
  have hsA : ∀ j, st (A j) = a j := fun j => by
    have := hargs j.castSucc
    simpa [ι] using this
  have hst0 : st (N 0) = t := by
    have := hargs (Fin.last r)
    simpa [ι] using this
  obtain ⟨s1, r1, v1, f1, l1⟩ := Pb.call_run ρb hρb A (N 1) (fun i l => hAb i l)
    (fun l => hNb 1 l) C a hCb st hlt hsA
  have hs1A : ∀ i, s1 (A i) = a i := fun i => by
    rw [f1 _ (hAN i 1) (fun l => (hAb i l).symm)]; exact hsA i
  have hs10 : s1 (N 0) = t := by
    rw [f1 _ (hne 0 1 (by decide)) (fun l => (hNb 0 l).symm)]; exact hst0
  let s2 := uniformRegWrite s1 (N 2) 0
  have hls2 : ∀ j, s2 j < C := fun j => uniformRegWrite_lt l1 _ (by omega) j
  let P : (Fin M → ℕ) → Prop := fun s =>
    (∀ j, s j < C) ∧ (∀ i, s (A i) = a i) ∧ s (N 0) = t ∧
      ∃ i, s (N 2) = i ∧ i ≤ t ∧ s (N 1) = (step a)^[i] (c0 a)
  have hP2 : P s2 := by
    refine ⟨hls2, fun i => ?_, ?_, 0, ?_, Nat.zero_le _, ?_⟩
    · change uniformRegWrite s1 (N 2) 0 (A i) = a i
      rw [uniformRegWrite_ne _ _ (hAN i 2), hs1A]
    · change uniformRegWrite s1 (N 2) 0 (N 0) = t
      rw [uniformRegWrite_ne _ _ (hne 0 2 (by decide)), hs10]
    · change uniformRegWrite s1 (N 2) 0 (N 2) = 0
      rw [uniformRegWrite_self]
    · change uniformRegWrite s1 (N 2) 0 (N 1) = _
      rw [uniformRegWrite_ne _ _ (hne 1 2 (by decide)), v1]
      rfl
  have hloop := RRun.loop_measure (C := C) (.lt (N 2) (N 0)) body P
    (fun s => s (N 0) - s (N 2)) (by
      rintro s ⟨hl, hsA', hs0, i, hi2, hit, hi1⟩ hb
      have hb' : s (N 2) < s (N 0) := hb
      have hilt : i < t := by omega
      have hXi : (step a)^[i] (c0 a) <
          rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) ^ E := hbd a t i hit
      have hcap : rCap (Fin.snoc (α := fun _ => ℕ) a ((step a)^[i] (c0 a))
          : Fin (r + 1) → ℕ) Pt.d ≤ C := by
        refine le_trans ?_ hC
        refine le_trans (rCap_snoc_le' a t _ E Pt.d hE hXi) (rCap_mono _ ?_)
        omega
      have hargsT : ∀ j, s (srcs j) =
          (Fin.snoc (α := fun _ => ℕ) a ((step a)^[i] (c0 a)) : Fin (r + 1) → ℕ) j := by
        intro j
        induction j using Fin.lastCases with
        | last => simp [srcs, hi1]
        | cast j => simp [srcs, hsA']
      obtain ⟨s', r', v', f', l'⟩ := Pt.call_run ρt hρt srcs (N 4) hsrc
        (fun l => hNt 4 l) C _ hcap s hl hargsT
      have hfr : ∀ x : Fin 5, x ≠ 4 → s' (N x) = s (N x) := fun x hx =>
        f' _ (hne x 4 hx) (fun l => (hNt x l).symm)
      have hfA : ∀ j, s' (A j) = s (A j) := fun j =>
        f' _ (hAN j 4) (fun l => (hAt j l).symm)
      have hv4 : s' (N 4) = step a ((step a)^[i] (c0 a)) := by
        rw [v']
        simp
      have hs2' : s' (N 2) = i := by rw [hfr 2 (by decide), hi2]
      have hD1 : (uniformRegWrite s' (N 1) (s' (N 4))) (N 2) + 1 < C := by
        rw [uniformRegWrite_ne _ _ (hne 2 1 (by decide)), hs2']
        omega
      have hbody : RRun C body s
          (uniformRegWrite (uniformRegWrite s' (N 1) (s' (N 4))) (N 2)
            ((uniformRegWrite s' (N 1) (s' (N 4))) (N 2) + 1)) :=
        RRun.seq r' (RRun.seq (RRun.copy (N 1) (N 4) s' (hne 1 4 (by decide)))
          (RRun.inc (N 2) _ hD1))
      refine ⟨_, hbody, ⟨RRun.capBound hbody hl, fun j => ?_, ?_, i + 1, ?_, by omega, ?_⟩, ?_⟩
      · rw [uniformRegWrite_ne _ _ (hAN j 2), uniformRegWrite_ne _ _ (hAN j 1), hfA, hsA']
      · rw [uniformRegWrite_ne _ _ (hne 0 2 (by decide)),
          uniformRegWrite_ne _ _ (hne 0 1 (by decide)), hfr 0 (by decide), hs0]
      · rw [uniformRegWrite_self, uniformRegWrite_ne _ _ (hne 2 1 (by decide)), hs2']
      · rw [uniformRegWrite_ne _ _ (hne 1 2 (by decide)), uniformRegWrite_self, hv4,
          Function.iterate_succ_apply']
      · show (uniformRegWrite (uniformRegWrite s' (N 1) (s' (N 4))) (N 2)
            ((uniformRegWrite s' (N 1) (s' (N 4))) (N 2) + 1)) (N 0) -
          (uniformRegWrite (uniformRegWrite s' (N 1) (s' (N 4))) (N 2)
            ((uniformRegWrite s' (N 1) (s' (N 4))) (N 2) + 1)) (N 2) < s (N 0) - s (N 2)
        rw [uniformRegWrite_self, uniformRegWrite_ne _ _ (hne 0 2 (by decide)),
          uniformRegWrite_ne _ _ (hne 0 1 (by decide)), hfr 0 (by decide), hs0,
          uniformRegWrite_ne _ _ (hne 2 1 (by decide)), hs2', hi2]
        omega) s2 hP2
  obtain ⟨s3, r3, ⟨_, _, h30, i, hi2, hit, hi1⟩, hnb⟩ := hloop
  have hnb' : ¬ s3 (N 2) < s3 (N 0) := hnb
  have hit' : i = t := by omega
  subst hit'
  exact ⟨s3, RRun.seq r1 (RRun.seq (RRun.clear (N 2) s1) r3), hi1⟩

end Agafonov.Holzer
