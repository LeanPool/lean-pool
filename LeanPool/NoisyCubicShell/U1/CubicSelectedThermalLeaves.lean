/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalBlocks
public import LeanPool.NoisyCubicShell.U1.CubicSelectedMagnetization

/-! # Cubic Selected Thermal Leaves -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual selected one-site law at a physical site, expressed on bits. -/
def selectedThermalSiteMass (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (q : Site) (b : Bit) :
    ℝ :=
  selectedThermalAtom u hu hs (fun _ : Unit => q) (fun _ => b)

theorem selectedThermalSiteMass_nonneg (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (q : Site)
    (b : Bit) : 0 ≤ selectedThermalSiteMass u hu hs q b :=
  selectedThermalAtom_nonneg u hu hs _ _

theorem selectedThermalSiteMass_total (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (q : Site) :
    ∑ b, selectedThermalSiteMass u hu hs q b = 1 := by
  calc
    _ = ∑ v : Unit → Bit, selectedThermalAtom u hu hs (fun _ : Unit => q) v :=
      Fintype.sum_equiv (Equiv.funUnique Unit Bit).symm _ _ (fun _ => rfl)
    _ = 1 := by
      convert selectedThermalAtom_total u hu hs (fun _ : Unit => q) using 1
      exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)

theorem selectedThermalBiasLower_pos (u : ℝ) (hs : 629856 * u < 1) :
    0 < 1 - 2 * (157464 * u / (1 - 157464 * u)) :=
  by
  have hden : 0 < 1 - 157464 * u := by linarith only [hs]
  have hR : 157464 * u / (1 - 157464 * u) < (1 : ℝ) / 2 :=
    by
    apply (div_lt_iff₀ hden).2
    linarith only [hs]
  linarith only [hR]

/-- Every actual site marginal has the same uniform positive lower bound
for its sign mean. This bound uses the local fault estimate at that site. -/
theorem selectedThermalSiteMass_bias (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (q : Site) :
    1 - 2 * (157464 * u / (1 - 157464 * u)) ≤
      ∑ b, selectedThermalSiteMass u hu hs q b * bitSign b :=
  by
  let μ := selectedThermalAtom u hu hs (fun _ : Unit => q)
  have hFault : finiteEventMass μ (fun v => v () ≠ 0) ≤ 157464 * u / (1 - 157464 * u) :=
    by
    convert selectedThermal_point_fault u hu hs (fun _ : Unit => q) () using 1
    unfold finiteEventMass
    exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)
  have hval (v : Unit → Bit) :
    μ v * bitSign (v ()) = μ v - 2 * (if v () ≠ 0 then μ v else 0) :=
    by
    rw [bitSign_eq_defect]
    by_cases hv : v () = 0
    · simp [hv]
    · simp [hv]
      ring
  have hMean : (∑ v, μ v * bitSign (v ())) = 1 - 2 * finiteEventMass μ (fun v => v () ≠ 0) :=
    by
    have hMass : (∑ v, if v () ≠ 0 then μ v else 0) = finiteEventMass μ (fun v => v () ≠ 0) :=
      by
      unfold finiteEventMass
      apply sum_congr rfl
      intro v _
      by_cases hv : v () = 0 <;> simp [hv]
    simp_rw [hval, sum_sub_distrib, ← mul_sum]
    have hTotal : (∑ v, μ v) = 1 :=
      by
      convert selectedThermalAtom_total u hu hs (fun _ : Unit => q) using 1
      exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)
    rw [hTotal, hMass]
  calc
    _ ≤ 1 - 2 * finiteEventMass μ (fun v => v () ≠ 0) := by linarith only [hFault]
    _ = ∑ v, μ v * bitSign (v ()) := hMean.symm
    _ = _ :=
      Fintype.sum_equiv (Equiv.funUnique Unit Bit) _ _
        (by
          intro v
          have hv : (fun _ : Unit => v ()) = v := funext fun x => by cases x; rfl
          change μ v * bitSign (v ()) = μ (fun _ => v ()) * bitSign (v ())
          rw [hv])

private theorem sum_weighted_panel_average {A B : Type*} [Fintype A] [Fintype B] (μ : A → ℝ)
    (ν : B → ℝ) (f : A → B → ℝ) :
    (∑ a, ∑ b, μ a * ν b * f a b) = ∑ b, ν b * (∑ a, μ a * f a b) := by
  calc
    _ = ∑ b, ∑ a, μ a * ν b * f a b := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring

private theorem selectedThermalSiteMass_cons_sum (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    {n : ℕ} (q : Fin (n + 1) → Site) (f : (Fin (n + 1) → Bit) → ℝ) :
    (∑ v, (∏ i, selectedThermalSiteMass u hu hs (q i) (v i)) * f v) =
      ∑ a : Unit → Bit,
        ∑ b : Fin n → Bit,
          selectedThermalAtom u hu hs (fun _ : Unit => q 0) a *
              (∏ i, selectedThermalSiteMass u hu hs (q i.succ) (b i)) *
            f (Fin.cons (a ()) b) :=
  by
  let μ := selectedThermalAtom u hu hs (fun _ : Unit => q 0)
  let weight (i : Fin (n + 1)) := selectedThermalSiteMass u hu hs (q i)
  let e : (Unit → Bit) × (Fin n → Bit) ≃ (Fin (n + 1) → Bit) :=
    (Equiv.prodCongr (Equiv.funUnique Unit Bit) (Equiv.refl _)).trans
      (Fin.consEquiv (fun _ : Fin (n + 1) => Bit))
  let pairWeight (p : (Unit → Bit) × (Fin n → Bit)) :=
    μ p.1 * (∏ i, weight i.succ (p.2 i)) * f (Fin.cons (p.1 ()) p.2)
  symm
  calc
    _ = ∑ p, pairWeight p := (Fintype.sum_prod_type pairWeight).symm
    _ = _ :=
      by
      refine Fintype.sum_equiv e pairWeight (fun v => (∏ i, weight i (v i)) * f v) ?_
      rintro ⟨a, b⟩
      let word : Fin (n + 1) → Bit := Fin.cons (a ()) b
      have he : e (a, b) = word := rfl
      rw [he]
      have hSplit : (∏ i, weight i (word i)) = weight 0 (a ()) * (∏ i, weight i.succ (b i)) :=
        by
        simpa only [word, Fin.cons_zero, Fin.cons_succ] using
          Fin.prod_univ_succ (fun i => weight i (word i))
      have hHead : weight 0 (a ()) = μ a :=
        by
        have ha : (fun _ : Unit => a ()) = a := funext fun x => by cases x; rfl
        exact congrArg μ ha
      exact
        congrArg (fun r => r * f word)
          ((congrArg (fun t => t * (∏ i, weight i.succ (b i))) hHead).symm.trans hSplit.symm)

private theorem selectedThermal_leavesFin_compare
    (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (M n : ℕ)
    (q : Fin n → Site) (hfar : ∀ i j, i ≠ j → ¬cubicShort (3*M) (q i-q j))
    (f : (Fin n → Bit) → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    |(∑ v, selectedThermalAtom u hu hs q v * f v) -
      (∑ v, (∏ i, selectedThermalSiteMass u hu hs (q i) (v i)) * f v)| ≤
      (n : ℝ) * ((629856*u)^M / (1-629856*u)) := by
  classical
  let D := (629856*u)^M / (1-629856*u)
  change _ ≤ (n : ℝ) * D
  induction n with
  | zero =>
    let emptyTuple : Unique (Fin 0 → Bit) :=
      ⟨⟨Fin.elim0⟩, fun _ => funext fun i => Fin.elim0 i⟩
    have hTotal : (∑ v, selectedThermalAtom u hu hs q v) = 1 :=
      selectedThermalAtom_total u hu hs q
    simp only [Fintype.sum_unique, Fintype.prod_empty, one_mul] at hTotal ⊢
    simp [hTotal]
  | succ n ih =>
    let head : Unit → Site := fun _ => q 0
    let tail : Fin n → Site := q ∘ Fin.succ
    let μ := selectedThermalAtom u hu hs head
    let ν := selectedThermalAtom u hu hs tail
    let F (a : Unit → Bit) (b : Fin n → Bit) := f (Fin.cons (a ()) b)
    let g (b : Fin n → Bit) := ∑ a, μ a * F a b
    have hμ : ∀ a, 0 ≤ μ a := selectedThermalAtom_nonneg u hu hs head
    have hTotal : ∑ a, μ a = 1 := by
      convert selectedThermalAtom_total u hu hs head using 1
      exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)
    have hg (b : Fin n → Bit) : 0 ≤ g b ∧ g b ≤ 1 := by
      refine ⟨sum_nonneg (fun a _ => mul_nonneg (hμ a) (hf _).1), ?_⟩
      calc
        g b ≤ ∑ a, μ a := sum_le_sum fun a _ => mul_le_of_le_one_right (hμ a) (hf _).2
        _ = 1 := hTotal
    have hHeadFar (i : Unit) (j : Fin n) : ¬cubicShort (3*M) (head i-tail j) :=
      hfar 0 j.succ (Fin.succ_ne_zero _).symm
    have hTailFar (i j : Fin n) (hij : i ≠ j) : ¬cubicShort (3*M) (tail i-tail j) :=
      hfar i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    let emb : Unit ⊕ Fin n → Fin (n+1) := Sum.elim (fun _ => 0) Fin.succ
    have hq : q ∘ emb = Sum.elim head tail := by
      funext i
      cases i <;> rfl
    let J := ∑ v, selectedThermalAtom u hu hs q v * f v
    have hJoint :
        (∑ h, selectedThermalAtom u hu hs (Sum.elim head tail) h *
          F (h ∘ Sum.inl) (h ∘ Sum.inr)) = J := by
      have hpull := selectedThermalAtom_pullback u hu hs q emb
        (fun h => F (h ∘ Sum.inl) (h ∘ Sum.inr))
      have hobs (v : Fin (n+1) → Bit) :
          F ((v ∘ emb) ∘ Sum.inl) ((v ∘ emb) ∘ Sum.inr) = f v :=
        congrArg f (Fin.cons_self_tail v)
      rw [hq] at hpull
      simp_rw [hobs] at hpull
      convert hpull using 1 <;>
        exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)
    let I := ∑ b, ν b * g b
    have hFirst : |J-I| ≤ D := by
      have h : |(∑ h, selectedThermalAtom u hu hs (Sum.elim head tail) h *
          F (h ∘ Sum.inl) (h ∘ Sum.inr)) -
          (∑ a, ∑ b, μ a * ν b * F a b)| ≤ (Fintype.card Unit : ℝ) * D := by
        convert selectedThermal_blocks_compare u hu hs head tail M hHeadFar F
          (fun _ _ => hf _) using 3
        all_goals
          apply sum_congr (by ext i; simp only [mem_univ])
          intro i _
          first | rfl | exact sum_congr (by ext j; simp only [mem_univ]) (fun _ _ => rfl)
      rw [hJoint, sum_weighted_panel_average] at h
      simpa only [Fintype.card_unit, Nat.cast_one, one_mul] using h
    let P := ∑ b, (∏ i, selectedThermalSiteMass u hu hs (tail i) (b i)) * g b
    have hRest : |I-P| ≤ (n : ℝ) * D := ih tail hTailFar g hg
    have hProd :
        (∑ v, (∏ i, selectedThermalSiteMass u hu hs (q i) (v i)) * f v) = P := by
      calc
        _ = ∑ a, ∑ b, μ a * (∏ i, selectedThermalSiteMass u hu hs (tail i) (b i)) * F a b :=
          selectedThermalSiteMass_cons_sum u hu hs q f
        _ = P := sum_weighted_panel_average μ _ F
    rw [hProd]
    change |J-P| ≤ _
    calc
      |J-P| = |(J-I)+(I-P)| := by congr 1; ring
      _ ≤ |J-I| + |I-P| := abs_add_le _ _
      _ ≤ D + (n : ℝ) * D := add_le_add hFirst hRest
      _ = _ := by rw [Nat.cast_succ]; ring

/-- The selected law on mutually separated leaves is close to the product
of its actual one-site marginals for every [0,1]-valued observable. -/
theorem selectedThermal_leaves_compare {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (q : W → Site) (M : ℕ)
    (hfar : ∀ i j, i ≠ j → ¬cubicShort (3 * M) (q i - q j)) (f : (W → Bit) → ℝ)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    |(∑ v, selectedThermalAtom u hu hs q v * f v) -
          (∑ v,
            (∏ i, selectedThermalAtom u hu hs (fun _ : Unit => q i) (fun _ => v i)) * f v)| ≤
      (Fintype.card W : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  classical
  let e := (Fintype.equivFin W).symm
  let qFin := q ∘ e
  let g (v : Fin (Fintype.card W) → Bit) := f (v ∘ e.symm)
  have hfarFin (i j : Fin (Fintype.card W)) (hij : i ≠ j) :
    ¬cubicShort (3 * M) (qFin i - qFin j) := hfar (e i) (e j) (fun h => hij (e.injective h))
  have h :=
    selectedThermal_leavesFin_compare u hu hs M (Fintype.card W) qFin hfarFin g
      (fun _ => hf _)
  have hJoint :
    (∑ v, selectedThermalAtom u hu hs qFin v * g v) =
      ∑ v, selectedThermalAtom u hu hs q v * f v :=
    by
    have hpull := selectedThermalAtom_pullback u hu hs q e g
    have hObs (v : W → Bit) : g (v ∘ e) = f v :=
      by
      apply congrArg f
      funext i
      simp [Function.comp_apply]
    simp_rw [hObs] at hpull
    convert hpull using 1
    exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)
  have hProd :
    (∑ v, (∏ i, selectedThermalSiteMass u hu hs (qFin i) (v i)) * g v) =
      ∑ v, (∏ i, selectedThermalSiteMass u hu hs (q i) (v i)) * f v :=
    by
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bit)) _ _ ?_
    intro v
    change
      (∏ i, selectedThermalSiteMass u hu hs (qFin i) (v i)) * g v =
        (∏ i, selectedThermalSiteMass u hu hs (q i) (v (e.symm i))) * g v
    congr 1
    exact Fintype.prod_equiv e _ _ (fun i => by simp [qFin, Function.comp_apply])
  rw [hJoint, hProd] at h
  exact h

end
end U1.Chi
