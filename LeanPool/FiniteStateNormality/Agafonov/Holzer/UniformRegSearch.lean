/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegCompose

/-!
# Bounded search of register programs

Register-computable functions are closed under bounded least-witness search
(Holzer, Lemma 7).
-/

@[expose] public section



namespace Agafonov.Holzer

@[simp] theorem uniformRegWrite_self {m : ℕ} (a : Fin m → ℕ) (i : Fin m) (v : ℕ) :
    uniformRegWrite a i v i = v := by
  simp [uniformRegWrite]

theorem uniformRegWrite_ne {m : ℕ} (a : Fin m → ℕ) {i j : Fin m} (v : ℕ) (h : j ≠ i) :
    uniformRegWrite a i v j = a j := by
  simp [uniformRegWrite, h]

theorem rBase_snoc {r : ℕ} (a : Fin r → ℕ) (z : ℕ) :
    rBase (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) = rBase a + z + 1 := by
  have h : holzerIndexNorm (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) =
      holzerIndexNorm a + z := by
    unfold holzerIndexNorm
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
    rw [show (List.ofFn fun i : Fin r => a i) = List.ofFn a from rfl]
    omega
  unfold rBase
  rw [h]
  omega

/-- Capacity of an extended tuple whose new coordinate is below a power of the base. -/
theorem rCap_snoc_le {r : ℕ} (a : Fin r → ℕ) (z E dt : ℕ) (hE : 1 ≤ E)
    (hz : z < rBase a ^ E) :
    rCap (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) dt ≤
      rCap a ((E + 1) * (dt + 1)) := by
  have hN := rBase_ge a
  have hb : rBase (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) ≤ rBase a ^ (E + 1) := by
    rw [rBase_snoc]
    have h1 : rBase a ≤ rBase a ^ E := by
      calc rBase a = rBase a ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hE
    have h2 : rBase a ^ (E + 1) = rBase a * rBase a ^ E := by rw [pow_succ]; ring
    have h3 : 2 * rBase a ^ E ≤ rBase a * rBase a ^ E :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  unfold rCap
  calc rBase (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) ^ (dt + 1)
      ≤ (rBase a ^ (E + 1)) ^ (dt + 1) := Nat.pow_le_pow_left hb _
    _ = rBase a ^ ((E + 1) * (dt + 1)) := by rw [← pow_mul]
    _ ≤ rBase a ^ ((E + 1) * (dt + 1) + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)

theorem uniformRegWrite_lt {m C : ℕ} {a : Fin m → ℕ} (ha : ∀ j, a j < C) (i : Fin m) {v : ℕ}
    (hv : v < C) : ∀ j, uniformRegWrite a i v j < C := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hv
  · rw [uniformRegWrite_ne _ _ h]; exact ha j

/-- The index type of the register layout of a search. -/
abbrev RSearchT (r mb mt : ℕ) : Type := Fin r ⊕ Fin 5 ⊕ Fin mb ⊕ Fin mt

theorem rSearchLayout (r mb mt : ℕ) :
    ∃ (M : ℕ) (A : Fin r → Fin M) (N : Fin 5 → Fin M) (ρb : Fin mb → Fin M)
      (ρt : Fin mt → Fin M),
      Function.Injective A ∧ Function.Injective N ∧ Function.Injective ρb ∧
      Function.Injective ρt ∧ (∀ j n, A j ≠ N n) ∧ (∀ n l, N n ≠ ρb l) ∧
      (∀ n l, N n ≠ ρt l) ∧ (∀ j l, A j ≠ ρb l) ∧ (∀ j l, A j ≠ ρt l) := by
  let e : RSearchT r mb mt ≃ Fin (Fintype.card (RSearchT r mb mt)) := Fintype.equivFin _
  refine ⟨Fintype.card (RSearchT r mb mt), fun j => e (.inl j), fun n => e (.inr (.inl n)),
    fun l => e (.inr (.inr (.inl l))), fun l => e (.inr (.inr (.inr l))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simpa using e.injective h
  · intro x y h
    simpa using e.injective h
  · intro x y h
    simpa using e.injective h
  · intro x y h
    simpa using e.injective h
  · intro j n h
    simpa using e.injective h
  · intro n l h
    simpa using e.injective h
  · intro n l h
    simpa using e.injective h
  · intro j l h
    simpa using e.injective h
  · intro j l h
    simpa using e.injective h

/-- Register-computable functions are closed under bounded least-witness search. -/
theorem RegComp.search {r : ℕ} {bound : (Fin r → ℕ) → ℕ} {test : (Fin (r + 1) → ℕ) → ℕ}
    (hb : RegComp r bound) (ht : RegComp (r + 1) test) :
    RegComp r (holzerIndexSearch bound test) := by
  classical
  obtain ⟨Pb⟩ := hb
  obtain ⟨Pt⟩ := ht
  obtain ⟨M, A, N, ρb, ρt, hA, hN, hρb, hρt, hAN, hNb, hNt, hAb, hAt⟩ :=
    rSearchLayout r Pb.m Pt.m
  have hne : ∀ x y : Fin 5, x ≠ y → N x ≠ N y := fun x y h => hN.ne h
  let srcs : Fin (r + 1) → Fin M := Fin.snoc (α := fun _ => Fin M) A (N 1)
  have hsrc : ∀ i l, srcs i ≠ ρt l := by
    intro i l
    induction i using Fin.lastCases with
    | last => simpa [srcs] using hNt 1 l
    | cast j => simpa [srcs] using hAt j l
  let body : RCmd M := .ite (.lt (N 0) (N 1)) (.inc (N 3))
    (.seq (Pt.call ρt srcs (N 4))
      (.ite (.zero (N 4)) (.inc (N 1)) (.seq (.copy (N 2) (N 1)) (.inc (N 3)))))
  let prog : RCmd M := .seq (Pb.call ρb A (N 0))
    (.seq (.clear (N 1)) (.seq (.clear (N 2)) (.seq (.clear (N 3))
      (.repeatWhile (.zero (N 3)) body))))
  let E : ℕ := Pb.d + 1
  let dd : ℕ := (E + 1) * (Pt.d + 1) + E
  refine ⟨⟨M, prog, A, N 2, dd, hA, ?_⟩⟩
  intro a C hC st hlt hargs
  have hNa := rBase_ge a
  have hC3 : 3 ≤ C := le_trans (le_trans hNa (rBase_le_rCap a dd)) hC
  have hCb : rCap a Pb.d ≤ C := le_trans (rCap_mono a (by omega)) hC
  have hBlt : bound a < rBase a ^ E := Pb.value_lt a
  have hBC : bound a + 1 < C := by
    have h1 : rBase a ^ (E + 1) ≤ C :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega : E + 1 ≤ dd + 1)) hC
    have h2 : rBase a ^ (E + 1) = rBase a * rBase a ^ E := by rw [pow_succ]; ring
    have h3 : 3 * rBase a ^ E ≤ rBase a * rBase a ^ E := Nat.mul_le_mul_right _ hNa
    have h4 : 1 ≤ rBase a ^ E := Nat.one_le_pow _ _ (by omega)
    omega
  have loop : ∀ n z : ℕ, bound a + 1 - z = n → ∀ s : Fin M → ℕ,
      (∀ j, s j < C) → (∀ i, s (A i) = a i) → s (N 0) = bound a → s (N 1) = z →
      s (N 3) = 0 → s (N 2) = 0 → z ≤ bound a + 1 →
      (∀ j < z, test (Fin.snoc a j) = 0) →
      ∃ s', RRun C (.repeatWhile (.zero (N 3)) body) s s' ∧
        s' (N 2) = holzerIndexSearch bound test a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hn s hls hsA hsB hsZ hsD hsR hzle hzero
      by_cases hz : bound a < z
      · have hD1 : s (N 3) + 1 < C := by rw [hsD]; omega
        have hbody : RRun C body s (uniformRegWrite s (N 3) (s (N 3) + 1)) :=
          RRun.iteT (by change s (N 0) < s (N 1); omega) (RRun.inc (N 3) s hD1)
        refine ⟨uniformRegWrite s (N 3) (s (N 3) + 1),
          RRun.loopStep (by change s (N 3) = 0; exact hsD) hbody (RRun.loopDone ?_), ?_⟩
        · change ¬ (uniformRegWrite s (N 3) (s (N 3) + 1) (N 3) = 0)
          simp [hsD]
        · rw [uniformRegWrite_ne _ _ (hne 2 3 (by decide))]
          have : ¬ ∃ j, j ≤ bound a ∧ test (Fin.snoc a j) ≠ 0 := by
            rintro ⟨j, hj, hj0⟩
            exact hj0 (hzero j (by omega))
          unfold holzerIndexSearch
          rw [dite_eq_right this]
          exact hsR
      · have hz' : z ≤ bound a := by omega
        have hzlt : z < rBase a ^ E := lt_of_le_of_lt hz' hBlt
        have hCt : rCap (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) Pt.d ≤ C := by
          refine le_trans ?_ hC
          exact le_trans (rCap_snoc_le a z E Pt.d (by omega) hzlt)
            (rCap_mono a (Nat.le_add_right _ _))
        have hargsT : ∀ i, s (srcs i) =
            (Fin.snoc (α := fun _ => ℕ) a z : Fin (r + 1) → ℕ) i := by
          intro i
          induction i using Fin.lastCases with
          | last => simp [srcs, hsZ]
          | cast j => simp [srcs, hsA]
        obtain ⟨s', r', v', f', l'⟩ := Pt.call_run ρt hρt srcs (N 4) hsrc
          (fun l => hNt 4 l) C _ hCt s hls hargsT
        have hfr : ∀ x : Fin 5, x ≠ 4 → s' (N x) = s (N x) := fun x hx =>
          f' _ (hne x 4 hx) (fun l => (hNt x l).symm)
        have hfA : ∀ i, s' (A i) = s (A i) := fun i =>
          f' _ (hAN i 4) (fun l => (hAt i l).symm)
        by_cases hv : test (Fin.snoc a z) = 0
        · have hZ1 : s' (N 1) + 1 < C := by
            rw [hfr 1 (by decide), hsZ]; omega
          have hbody : RRun C body s (uniformRegWrite s' (N 1) (s' (N 1) + 1)) :=
            RRun.iteF (by change ¬ s (N 0) < s (N 1); omega)
              (RRun.seq r' (RRun.iteT (by change s' (N 4) = 0; rw [v']; exact hv)
                (RRun.inc (N 1) s' hZ1)))
          have hls2 := RRun.capBound hbody hls
          obtain ⟨s3, r3, v3⟩ := ih (bound a + 1 - (z + 1)) (by omega) (z + 1) rfl
            (uniformRegWrite s' (N 1) (s' (N 1) + 1)) hls2
            (fun i => by
              rw [uniformRegWrite_ne _ _ (hAN i 1), hfA, hsA])
            (by rw [uniformRegWrite_ne _ _ (hne 0 1 (by decide)), hfr 0 (by decide), hsB])
            (by rw [uniformRegWrite_self, hfr 1 (by decide), hsZ])
            (by rw [uniformRegWrite_ne _ _ (hne 3 1 (by decide)), hfr 3 (by decide), hsD])
            (by rw [uniformRegWrite_ne _ _ (hne 2 1 (by decide)), hfr 2 (by decide), hsR])
            (by omega)
            (fun j hj => by
              by_cases hjz : j = z
              · subst hjz; exact hv
              · exact hzero j (by omega))
          exact ⟨s3, RRun.loopStep (by change s (N 3) = 0; exact hsD) hbody r3, v3⟩
        · have hD1 : (uniformRegWrite s' (N 2) (s' (N 1)) (N 3)) + 1 < C := by
            rw [uniformRegWrite_ne _ _ (hne 3 2 (by decide)), hfr 3 (by decide), hsD]; omega
          have hbody : RRun C body s
              (uniformRegWrite (uniformRegWrite s' (N 2) (s' (N 1))) (N 3)
                (uniformRegWrite s' (N 2) (s' (N 1)) (N 3) + 1)) :=
            RRun.iteF (by change ¬ s (N 0) < s (N 1); omega)
              (RRun.seq r' (RRun.iteF (by change ¬ s' (N 4) = 0; rw [v']; exact hv)
                (RRun.seq (RRun.copy (N 2) (N 1) s' (hne 2 1 (by decide)))
                  (RRun.inc (N 3) _ hD1))))
          refine ⟨_, RRun.loopStep (by change s (N 3) = 0; exact hsD) hbody
            (RRun.loopDone ?_), ?_⟩
          · change ¬ (uniformRegWrite _ (N 3) _ (N 3) = 0)
            simp
          · rw [uniformRegWrite_ne _ _ (hne 2 3 (by decide)), uniformRegWrite_self,
              hfr 1 (by decide), hsZ]
            have hex : ∃ j, j ≤ bound a ∧ test (Fin.snoc a j) ≠ 0 := ⟨z, hz', hv⟩
            unfold holzerIndexSearch
            rw [dite_eq_left hex]
            symm
            rw [Nat.find_eq_iff]
            exact ⟨⟨hz', hv⟩, fun j hj hjp => hjp.2 (hzero j hj)⟩
  obtain ⟨s1, r1, v1, f1, l1⟩ := Pb.call_run ρb hρb A (N 0) (fun i l => hAb i l)
    (fun l => hNb 0 l) C a hCb st hlt hargs
  have hfA1 : ∀ i, s1 (A i) = a i := fun i => by
    rw [f1 _ (hAN i 0) (fun l => (hAb i l).symm)]; exact hargs i
  have hfN : ∀ x : Fin 5, x ≠ 0 → s1 (N x) = st (N x) := fun x hx =>
    f1 _ (hne x 0 hx) (fun l => (hNb x l).symm)
  let s2 := uniformRegWrite (uniformRegWrite (uniformRegWrite s1 (N 1) 0) (N 2) 0) (N 3) 0
  have hls2 : ∀ j, s2 j < C := fun j =>
    uniformRegWrite_lt (uniformRegWrite_lt (uniformRegWrite_lt l1 _ (by omega)) _ (by omega))
      _ (by omega) j
  obtain ⟨s3, r3, v3⟩ := loop (bound a + 1) 0 (by omega) s2 hls2
    (fun i => by
      change uniformRegWrite (uniformRegWrite (uniformRegWrite s1 (N 1) 0) (N 2) 0) (N 3) 0
        (A i) = a i
      rw [uniformRegWrite_ne _ _ (hAN i 3), uniformRegWrite_ne _ _ (hAN i 2),
        uniformRegWrite_ne _ _ (hAN i 1), hfA1])
    (by
      change uniformRegWrite (uniformRegWrite (uniformRegWrite s1 (N 1) 0) (N 2) 0) (N 3) 0
        (N 0) = bound a
      rw [uniformRegWrite_ne _ _ (hne 0 3 (by decide)),
        uniformRegWrite_ne _ _ (hne 0 2 (by decide)),
        uniformRegWrite_ne _ _ (hne 0 1 (by decide))]
      exact v1)
    (by
      change uniformRegWrite (uniformRegWrite (uniformRegWrite s1 (N 1) 0) (N 2) 0) (N 3) 0
        (N 1) = 0
      rw [uniformRegWrite_ne _ _ (hne 1 3 (by decide)),
        uniformRegWrite_ne _ _ (hne 1 2 (by decide)), uniformRegWrite_self])
    (by
      change uniformRegWrite (uniformRegWrite (uniformRegWrite s1 (N 1) 0) (N 2) 0) (N 3) 0
        (N 3) = 0
      rw [uniformRegWrite_self])
    (by
      change uniformRegWrite (uniformRegWrite (uniformRegWrite s1 (N 1) 0) (N 2) 0) (N 3) 0
        (N 2) = 0
      rw [uniformRegWrite_ne _ _ (hne 2 3 (by decide)), uniformRegWrite_self])
    (by omega) (fun j hj => absurd hj (Nat.not_lt_zero _))
  exact ⟨s3, RRun.seq r1 (RRun.seq (RRun.clear (N 1) s1) (RRun.seq (RRun.clear (N 2) _)
    (RRun.seq (RRun.clear (N 3) _) r3))), v3⟩

end Agafonov.Holzer
