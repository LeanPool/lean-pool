/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Records

/-!
# Finite previews for heterogeneous serial schedules

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, Theorem 1. At a fixed physical horizon each tape needs a
preview no longer than the horizon. Uniform previews give precisely
the state-dependent transition kernel, even with unequal alphabets.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open scoped BigOperators

noncomputable section

/-- Accumulated edge score under bounded primary and oracle previews. -/
def previewScore {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (score : Fin q × (Fin a ⊕ Fin b) → ℝ) :
    ℕ → Fin q → List (Fin a) → List (Fin b) → ℝ
  | 0, _, _, _ => 0
  | n+1, p, U, V =>
    match M.table p with
    | .inl f =>
      match U with
      | [] => 0
      | c::u => score (p,.inl c) + previewScore M score n (f c) u V
    | .inr f =>
      match V with
      | [] => 0
      | c::v => score (p,.inr c) + previewScore M score n (f c) U v

/-- In the enabled closed class, a sufficient preview determines a legal
finite path and the two unused suffixes. -/
theorem record_class_preview {a b d q : ℕ} (C : SerialTransducer a b d (Fin q))
    (K : Set (Fin q)) (hK : C.driver.completeTable.ClosedClass K)
    (henabled : ∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c →
      codingEnabled C.driver p c)
    (n : ℕ) (p : Fin q) (hp : p ∈ K) (U : List (Fin a)) (V : List (Fin b))
    (hU : n ≤ U.length) (hV : n ≤ V.length) :
    ∃ r w u v o U' V', r ∈ K ∧ RecordPath C r p w u v o ∧ w.length = n ∧
      U = u ++ U' ∧ V = v ++ V' ∧
      previewScore C.driver.completeTable codingPrimaryScore n p U V = (u.length : ℝ) ∧
      previewScore C.driver.completeTable (codingOutputScore C) n p U V = (o.length : ℝ) := by
  induction n generalizing p U V with
  | zero => exact ⟨p, [], [], [], [], U, V, hp, .nil, rfl, rfl, rfl, by simp [previewScore],
    by simp [previewScore]⟩
  | succ n ih =>
    let M := C.driver.completeTable
    cases ht : M.table p with
    | inl f =>
      cases U with
      | nil => simp at hU
      | cons c U =>
        have htar : M.target p (.inl c) = some (f c) := by
          simp [CompleteDriver.target, ht]
        have hm := hK.2.2 p hp (f c) ⟨.inl c, htar⟩
        have he := record_target_partial htar (henabled p hp _ (record_target_allowed htar))
        obtain ⟨r,w,u,v,o,U',V',hr,hpath,hw,hu,hv,hleft,hout⟩ :=
          ih (f c) hm U V (by simpa using hU) (Nat.le_of_succ_le hV)
        refine ⟨r, .inl c::w, c::u, v, C.emit p (.inl c) ++ o, U', V',
          hr, .left he hpath, by simp [hw], ?_, hv, ?_, ?_⟩
        · exact congrArg (List.cons c) hu
        · change previewScore M codingPrimaryScore n (f c) U V = _ at hleft
          change previewScore M codingPrimaryScore (n+1) p (c::U) V = _
          rw [previewScore, ht]
          simp [hleft, add_comm]
        · change previewScore M (codingOutputScore C) n (f c) U V = _ at hout
          change previewScore M (codingOutputScore C) (n+1) p (c::U) V = _
          rw [previewScore, ht]
          simp [hout, codingOutputScore]
    | inr f =>
      cases V with
      | nil => simp at hV
      | cons c V =>
        have htar : M.target p (.inr c) = some (f c) := by
          simp [CompleteDriver.target, ht]
        have hm := hK.2.2 p hp (f c) ⟨.inr c, htar⟩
        have he := record_target_partial htar (henabled p hp _ (record_target_allowed htar))
        obtain ⟨r,w,u,v,o,U',V',hr,hpath,hw,hu,hv,hleft,hout⟩ :=
          ih (f c) hm U V (Nat.le_of_succ_le hU) (by simpa using hV)
        refine ⟨r, .inr c::w, u, c::v, C.emit p (.inr c) ++ o, U', V',
          hr, .right he hpath, by simp [hw], hu, ?_, ?_, ?_⟩
        · exact congrArg (List.cons c) hv
        · change previewScore M codingPrimaryScore n (f c) U V = _ at hleft
          change previewScore M codingPrimaryScore (n+1) p U (c::V) = _
          rw [previewScore, ht]
          simp [hleft]
        · change previewScore M (codingOutputScore C) n (f c) U V = _ at hout
          change previewScore M (codingOutputScore C) (n+1) p U (c::V) = _
          rw [previewScore, ht]
          simp [hout, codingOutputScore]

/-- Uniform average of a real score on fixed-length words. -/
def previewAverage {a k : ℕ} (F : (Fin k → Fin a) → ℝ) : ℝ :=
  (∑ u, F u)/(a : ℝ)^k

private theorem preview_average_const {a k : ℕ} (ha : 0 < a) (c : ℝ) :
    previewAverage (a := a) (k := k) (fun _ => c) = c := by
  classical
  have h : (a : ℝ)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne')
  calc
    _ = ((a : ℝ)^k * c)/(a : ℝ)^k := by
      simp only [previewAverage, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ = c := mul_div_cancel_left₀ c h

private theorem preview_average_affine {a k : ℕ} (ha : 0 < a) (c : ℝ)
    (F : (Fin k → Fin a) → ℝ) :
    previewAverage (fun u => c + F u) = c + previewAverage F := by
  have hc : (∑ _u : Fin k → Fin a, c)/(a : ℝ)^k = c :=
    preview_average_const (k := k) ha c
  unfold previewAverage
  rw [Finset.sum_add_distrib, add_div, hc]

private theorem preview_average_cons {a k : ℕ}
    (F : (Fin (k + 1) → Fin a) → ℝ) :
    previewAverage F = (∑ c : Fin a, previewAverage (fun u => F (Fin.cons c u)))/(a : ℝ) := by
  classical
  let e : (Fin a × (Fin k → Fin a)) ≃ (Fin (k+1) → Fin a) :=
    Fin.consEquiv (fun _ : Fin (k+1) => Fin a)
  have hs : (∑ w : Fin (k+1) → Fin a, F w) =
      ∑ c : Fin a, ∑ u : Fin k → Fin a, F (Fin.cons c u) := by
    calc
      _ = ∑ z : Fin a × (Fin k → Fin a), F (e z) := (e.sum_comp F).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro u _
        rfl
  unfold previewAverage
  rw [hs, pow_succ, ← div_div]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Averaging over the two independent previews may use either order. -/
theorem preview_average_comm {a b k l : ℕ} (F : (Fin k → Fin a) → (Fin l → Fin b) → ℝ) :
    previewAverage (fun u => previewAverage (F u)) =
      previewAverage (fun v => previewAverage (fun u => F u v)) := by
  classical
  simp only [previewAverage, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

private theorem preview_average_congr {a k : ℕ}
    {F G : (Fin k → Fin a) → ℝ} (h : ∀ u, F u = G u) :
    previewAverage F = previewAverage G :=
  congrArg (previewAverage (a := a) (k := k)) (funext h)

/-- Mean score of the possible letters read at the given state. -/
def previewRowScore {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (score : Fin q × (Fin a ⊕ Fin b) → ℝ) (p : Fin q) : ℝ :=
  match M.table p with
  | .inl _ => (∑ c : Fin a, score (p,.inl c))/(a : ℝ)
  | .inr _ => (∑ c : Fin b, score (p,.inr c))/(b : ℝ)

/-- Expected cumulative score given the initial state and a physical horizon. -/
def previewExpectation {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (score : Fin q × (Fin a ⊕ Fin b) → ℝ) : ℕ → Fin q → ℝ
  | 0, _ => 0
  | n+1, p => previewRowScore M score p +
      (∑ r, M.kernel p r * previewExpectation M score n r)

private theorem preview_kernel_left {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (f : Fin a → Fin q) (h : M.table p = .inl f) (v : Fin q → ℝ) :
    (∑ c : Fin a, v (f c))/(a : ℝ) = ∑ r, M.kernel p r * v r := by
  classical
  refine (coding_fibre_average f v).trans ?_
  simp only [CompleteDriver.kernel, h]
  apply Finset.sum_congr rfl
  intro r _
  apply congrArg (fun z : ℝ => z * v r)
  apply congrArg (fun k : ℕ => (k : ℝ) / (a : ℝ))
  apply congrArg Finset.card
  ext c
  simp only [Finset.mem_filter]

private theorem preview_kernel_right {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (f : Fin b → Fin q) (h : M.table p = .inr f) (v : Fin q → ℝ) :
    (∑ c : Fin b, v (f c))/(b : ℝ) = ∑ r, M.kernel p r * v r := by
  classical
  refine (coding_fibre_average f v).trans ?_
  simp only [CompleteDriver.kernel, h]
  apply Finset.sum_congr rfl
  intro r _
  apply congrArg (fun z : ℝ => z * v r)
  apply congrArg (fun k : ℕ => (k : ℝ) / (b : ℝ))
  apply congrArg Finset.card
  ext c
  simp only [Finset.mem_filter]

private theorem preview_average_split {a : ℕ} (f g : Fin a → ℝ) :
    (∑ c, (f c + g c))/(a : ℝ) =
      (∑ c, f c)/(a : ℝ) + (∑ c, g c)/(a : ℝ) := by
  rw [Finset.sum_add_distrib, add_div]

/-- Uniform independent previews of sufficient lengths give the cumulative
kernel expectation. Only the requested tape contributes a draw at each step. -/
theorem preview_average_eq_expectation {a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (M : CompleteDriver a b (Fin q)) (score : Fin q × (Fin a ⊕ Fin b) → ℝ)
    (n k l : ℕ) (hk : n ≤ k) (hl : n ≤ l) (p : Fin q) :
    previewAverage (fun v : Fin l → Fin b => previewAverage (fun u : Fin k → Fin a =>
      previewScore M score n p (List.ofFn u) (List.ofFn v))) =
        previewExpectation M score n p := by
  classical
  induction n generalizing k l p with
  | zero => simp [previewScore, previewExpectation, previewAverage]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases l with
      | zero => omega
      | succ l =>
        have hk' : n ≤ k := by omega
        have hl' : n ≤ l := by omega
        let F (u : Fin (k+1) → Fin a) (v : Fin (l+1) → Fin b) :=
          previewScore M score (n+1) p (List.ofFn u) (List.ofFn v)
        change previewAverage (fun v => previewAverage (fun u => F u v)) =
          previewExpectation M score (n+1) p
        cases ht : M.table p with
        | inl f =>
          have hterm (c : Fin a) :
              previewAverage (fun u : Fin k → Fin a =>
                previewAverage (F (Fin.cons c u))) =
                score (p,.inl c) + previewExpectation M score n (f c) := by
            let G (u : Fin k → Fin a) (v : Fin (l+1) → Fin b) :=
              previewScore M score n (f c) (List.ofFn u) (List.ofFn v)
            have hp (u : Fin k → Fin a) :
                previewAverage (F (Fin.cons c u)) =
                  score (p,.inl c) + previewAverage (G u) := by
              change previewAverage (fun v : Fin (l+1) → Fin b =>
                previewScore M score (n+1) p
                  (List.ofFn (Fin.cons c u)) (List.ofFn v)) =
                score (p,.inl c) +
                  previewAverage (fun v : Fin (l+1) → Fin b =>
                    previewScore M score n (f c) (List.ofFn u) (List.ofFn v))
              simp only [List.ofFn_cons, previewScore, ht]
              exact preview_average_affine hb _ _
            have hinner :
                previewAverage (fun u : Fin k → Fin a =>
                  previewAverage (G u)) =
                  previewExpectation M score n (f c) := by
              calc
                _ = previewAverage (fun v : Fin (l+1) → Fin b =>
                      previewAverage (fun u : Fin k → Fin a => G u v)) :=
                  preview_average_comm G
                _ = _ := ih k (l+1) hk' (by omega) (f c)
            calc
              _ = previewAverage (fun u : Fin k → Fin a =>
                    score (p,.inl c) + previewAverage (G u)) :=
                preview_average_congr hp
              _ = score (p,.inl c) + previewAverage
                    (fun u : Fin k → Fin a => previewAverage (G u)) :=
                preview_average_affine ha _ _
              _ = _ := congrArg (fun z : ℝ => score (p,.inl c) + z) hinner
          calc
            _ = previewAverage (fun u : Fin (k+1) → Fin a =>
                  previewAverage (F u)) :=
              (preview_average_comm F).symm
            _ = (∑ c : Fin a, previewAverage (fun u : Fin k → Fin a =>
                  previewAverage (F (Fin.cons c u))))/(a : ℝ) :=
              preview_average_cons (fun u => previewAverage (F u))
            _ = (∑ c : Fin a, (score (p,.inl c) +
                  previewExpectation M score n (f c)))/(a : ℝ) :=
              congrArg (fun z : ℝ => z/(a : ℝ))
                (Finset.sum_congr rfl (fun c _ => hterm c))
            _ = (∑ c : Fin a, score (p,.inl c))/(a : ℝ) +
                  (∑ r, M.kernel p r * previewExpectation M score n r) := by
              rw [preview_average_split,
                preview_kernel_left M p f ht (previewExpectation M score n)]
            _ = _ := by
              simp only [previewExpectation, previewRowScore, ht]
        | inr f =>
          have hterm (c : Fin b) :
              previewAverage (fun v : Fin l → Fin b =>
                previewAverage (fun u : Fin (k+1) → Fin a =>
                  F u (Fin.cons c v))) =
                score (p,.inr c) + previewExpectation M score n (f c) := by
            let G (u : Fin (k+1) → Fin a) (v : Fin l → Fin b) :=
              previewScore M score n (f c) (List.ofFn u) (List.ofFn v)
            have hp (v : Fin l → Fin b) :
                previewAverage (fun u : Fin (k+1) → Fin a =>
                  F u (Fin.cons c v)) =
                  score (p,.inr c) + previewAverage
                    (fun u : Fin (k+1) → Fin a => G u v) := by
              change previewAverage (fun u : Fin (k+1) → Fin a =>
                previewScore M score (n+1) p
                  (List.ofFn u) (List.ofFn (Fin.cons c v))) =
                score (p,.inr c) +
                  previewAverage (fun u : Fin (k+1) → Fin a =>
                    previewScore M score n (f c) (List.ofFn u) (List.ofFn v))
              simp only [List.ofFn_cons, previewScore, ht]
              exact preview_average_affine ha _ _
            have hinner :
                previewAverage (fun v : Fin l → Fin b =>
                  previewAverage (fun u : Fin (k+1) → Fin a => G u v)) =
                  previewExpectation M score n (f c) :=
              ih (k+1) l (by omega) hl' (f c)
            calc
              _ = previewAverage (fun v : Fin l → Fin b =>
                    score (p,.inr c) + previewAverage
                      (fun u : Fin (k+1) → Fin a => G u v)) :=
                preview_average_congr hp
              _ = score (p,.inr c) +
                    previewAverage (fun v : Fin l → Fin b =>
                      previewAverage (fun u : Fin (k+1) → Fin a => G u v)) :=
                preview_average_affine hb _ _
              _ = _ := congrArg (fun z : ℝ => score (p,.inr c) + z) hinner
          calc
            _ = (∑ c : Fin b, previewAverage (fun v : Fin l → Fin b =>
                  previewAverage (fun u : Fin (k+1) → Fin a =>
                    F u (Fin.cons c v))))/(b : ℝ) :=
              preview_average_cons
                (fun v => previewAverage (fun u => F u v))
            _ = (∑ c : Fin b, (score (p,.inr c) +
                  previewExpectation M score n (f c)))/(b : ℝ) :=
              congrArg (fun z : ℝ => z/(b : ℝ))
                (Finset.sum_congr rfl (fun c _ => hterm c))
            _ = (∑ c : Fin b, score (p,.inr c))/(b : ℝ) +
                  (∑ r, M.kernel p r * previewExpectation M score n r) := by
              rw [preview_average_split,
                preview_kernel_right M p f ht (previewExpectation M score n)]
            _ = _ := by
              simp only [previewExpectation, previewRowScore, ht]

private theorem preview_row_weighted {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (π : Fin q → ℝ) (score : Fin q × (Fin a ⊕ Fin b) → ℝ) :
    (∑ e, codingLaw M π e * score e) = ∑ p, π p * previewRowScore M score p := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_sum_type]
  cases ht : M.table p with
  | inl f =>
    simp [codingLaw,CompleteDriver.allowed,CompleteDriver.degree,previewRowScore,ht,
      ← Finset.mul_sum]
    ring
  | inr f =>
    simp [codingLaw,CompleteDriver.allowed,CompleteDriver.degree,previewRowScore,ht,
      ← Finset.mul_sum]
    ring

/-- Under a stationary initial law, the expected score of a physical
block is its length times the stationary one-step score. -/
theorem preview_expectation_stationary {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (π : Fin q → ℝ) (hπ : FiniteMarkov.IsStationary M.kernel π)
    (score : Fin q × (Fin a ⊕ Fin b) → ℝ) (n : ℕ) :
    (∑ p, π p * previewExpectation M score n p) =
      (n : ℝ) * (∑ e, codingLaw M π e * score e) := by
  induction n with
  | zero => simp [previewExpectation]
  | succ n ih =>
    simp only [previewExpectation, mul_add, Finset.sum_add_distrib, Nat.cast_succ]
    rw [← preview_row_weighted, coding_stationary_average M π hπ, ih]
    ring


end

end Agafonov.Becher.A3
