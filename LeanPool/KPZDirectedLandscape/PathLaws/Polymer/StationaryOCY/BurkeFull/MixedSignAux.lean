/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Notation
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.FirstMeeting

/-! # Mixed sign aux -/

@[expose] public section

/-!
# Mixed-level quenched switching

Z, `eq:mixed-sign-identification`, and R, `sw_prime`, `sw_postp`, `quen_c`.
Repeated first-jump conditioning implements conditioning on a finite prefix.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PathLaws.StationaryOCY.BF.MixedSign

/-- The rectangular sign increments and terminal cross term, before the
anchored terminal term is added; Z, `eq:mixed-sign-identification`. -/
noncomputable def switchingIntegrand {n : ℕ} (k : Fin (n + 1)) (x y : ℝ)
    (z : JumpTimes (n - k.val) × JumpTimes n) : ℝ :=
  (∑ j : Fin (n - k.val),
    fourSign (y + jump z.1 j.castSucc) (y + jump z.1 j.succ)
      (x + jump z.2 ⟨k.val + j.val, by omega⟩)
      (x + jump z.2 ⟨k.val + j.val + 1, by omega⟩)) +
    Real.sign (y + jump z.1 (Fin.last (n - k.val)) -
      (x + jump z.2 (Fin.last n)))

/-- Joint measurability permits signed prefix conditioning;
R, `sw_prime`, `sw_postp`. -/
theorem measurable_switchingIntegrand {n : ℕ} (k : Fin (n + 1)) (y : ℝ) :
    Measurable (fun p : ℝ × (JumpTimes (n - k.val) × JumpTimes n) =>
      switchingIntegrand k p.1 y p.2) := by
  have hdiff (i : Fin (n - k.val + 1)) (j : Fin (n + 1)) :
      Measurable (fun p : ℝ × (JumpTimes (n - k.val) × JumpTimes n) =>
        y + jump p.2.1 i - (p.1 + jump p.2.2 j)) :=
    (measurable_const.add ((measurable_jump i).comp (measurable_fst.comp measurable_snd))).sub
      (measurable_fst.add ((measurable_jump j).comp (measurable_snd.comp measurable_snd)))
  unfold switchingIntegrand fourSign
  exact (Finset.measurable_sum _ fun j _ =>
    (((measurable_real_sign.comp (hdiff j.succ _)).sub
      (measurable_real_sign.comp (hdiff j.castSucc _))).sub
      (measurable_real_sign.comp (hdiff j.succ _))).add
      (measurable_real_sign.comp (hdiff j.castSucc _))).add
      (measurable_real_sign.comp (hdiff _ _))

/-- The switching observable has a deterministic bound;
R, `quen_c`. -/
theorem switching_bound {n : ℕ} (k : Fin (n + 1)) (x y : ℝ)
    (z : JumpTimes (n - k.val) × JumpTimes n) :
    |switchingIntegrand k x y z| ≤ 4 * (n - k.val : ℕ) + 1 := by
  unfold switchingIntegrand
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_real_sign_le_one _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (n - k.val), (4 : ℝ) :=
      Finset.sum_le_sum fun _ _ => abs_fourSign_le_four _ _ _ _
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Boundedness gives the absolute integrability required for Fubini;
Z, `eq:mixed-sign-identification`. -/
theorem switching_integrable {n : ℕ} (k : Fin (n + 1)) (x y : ℝ)
    (μ : Measure (JumpTimes (n - k.val))) (ν : Measure (JumpTimes n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (switchingIntegrand k x y) (μ.prod ν) := by
  exact Integrable.of_bound
    ((measurable_switchingIntegrand k y).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (4 * (n - k.val : ℕ) + 1)
    (Eventually.of_forall fun z => switching_bound k x y z)

private theorem switching_section_integrable {n : ℕ} (k : Fin (n + 1)) (x y : ℝ)
    (γ : JumpTimes n) (μ : Measure (JumpTimes (n - k.val))) [IsProbabilityMeasure μ] :
    Integrable (fun η => switchingIntegrand k x y (η, γ)) μ := by
  have hm := (measurable_switchingIntegrand k y).comp
    ((measurable_const (a := x)).prodMk (measurable_id.prodMk (measurable_const (a := γ))))
  exact Integrable.of_bound hm.aestronglyMeasurable (4 * (n - k.val : ℕ) + 1)
    (Eventually.of_forall fun η => switching_bound k x y (η, γ))

private theorem switching_integrabilities {β : PositiveReal} {n : ℕ} (M : Model β n)
    (k : Fin (n + 1)) (x y : ℝ) :
    Integrable (switchingIntegrand k x y) ((Q M y k).prod (Q M x 0)) ∧
      Integrable (fun γ => Real.sign (y - x - jump γ k)) (Q M x 0) := by
  let μ : Measure (JumpTimes (n - k.val)) := Q M y k
  let ν : Measure (JumpTimes n) := Q M x 0
  have : IsProbabilityMeasure μ := (Q_probability M y k).2
  have : IsProbabilityMeasure ν := (Q_probability M x 0).2
  refine ⟨switching_integrable k x y μ ν, ?_⟩
  exact Integrable.of_bound (μ := ν)
    (measurable_real_sign.comp (measurable_const.sub (measurable_jump k))).aestronglyMeasurable
    1 (Eventually.of_forall fun γ => abs_real_sign_le_one _)

/-- Relabeling the upper environment and shifting the lower tail preserves
the conditional sign integral; R, `sw_prime`, `sw_postp`. -/
theorem upper_integral_succ {β : PositiveReal} {n : ℕ} (M : Model β (n + 1))
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (k : Fin (n + 1)) (x y t : ℝ) (γ : JumpTimes n) :
    Integrable (fun η => switchingIntegrand k.succ x y (η, firstJumpEquiv n (t, γ)))
      (Q M y k.succ) ∧
    Integrable (fun η => switchingIntegrand k (x + t) y (η, γ))
      (Q (upperModel M A hA hb) y k) ∧
    (∫ η, switchingIntegrand k.succ x y (η, firstJumpEquiv n (t, γ))
      ∂Q M y k.succ) =
    ∫ η, switchingIntegrand k (x + t) y (η, γ)
      ∂Q (upperModel M A hA hb) y k := by
  have hleftI := @switching_section_integrable (n + 1) k.succ x y
    (firstJumpEquiv n (t, γ)) (Q M y k.succ) (Q_probability M y k.succ).2
  have hrightI := @switching_section_integrable n k (x + t) y γ
    (Q (upperModel M A hA hb) y k) (Q_probability (upperModel M A hA hb) y k).2
  refine ⟨hleftI, hrightI, ?_⟩
  -- Keep the equal tail dimensions on a guarded carrier during relabeling.
  let D := {d : ℕ // d = n - k.val}
  let W : (d : D) → JumpTimes d.val → ℝ := fun d η =>
    Real.exp (β.val * (M.val (Fin.last n).succ (y + jump η (Fin.last d.val)) +
      ∑ j : Fin d.val,
        (M.val (⟨k.val + j.val, by have := d.property; omega⟩ : Fin (n + 1)).succ
          (y + jump η j.succ) -
        M.val (⟨k.val + j.val, by have := d.property; omega⟩ : Fin (n + 1)).succ
          (y + jump η j.castSucc))))
  let I : D → ℝ := fun d => ∫ η : JumpTimes d.val,
    ((∑ j : Fin d.val,
      fourSign (y + jump η j.castSucc) (y + jump η j.succ)
        (x + t + jump γ ⟨k.val + j.val, by have := d.property; omega⟩)
        (x + t + jump γ ⟨k.val + j.val + 1, by have := d.property; omega⟩)) +
      Real.sign (y + jump η (Fin.last d.val) - (x + t + jump γ (Fin.last n))))
    ∂(reference β d.val).withDensity (fun η => ENNReal.ofReal
      (normalization β d.val * W d η /
        (normalization β d.val * ∫ η, W d η ∂reference β d.val)))
  have hd : n + 1 - k.succ.val = n - k.val := by
    simp only [Fin.val_succ, Nat.add_sub_add_right]
  let d : D := ⟨n + 1 - k.succ.val, hd⟩
  have hleft : (∫ η, switchingIntegrand k.succ x y (η, firstJumpEquiv n (t, γ))
      ∂Q M y k.succ) = I d := by
    have hindex (j : Fin d.val) :
        (⟨k.succ.val + j.val, by have := d.property; dsimp [d] at *; omega⟩ :
          Fin (n + 1 + 1)) = (⟨k.val + j.val, by have := d.property; omega⟩ :
          Fin (n + 1)).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    have hindex' (j : Fin d.val) :
        (⟨k.succ.val + j.val + 1, by have := d.property; dsimp [d] at *; omega⟩ :
          Fin (n + 1 + 1)) = (⟨k.val + j.val + 1, by have := d.property; omega⟩ :
          Fin (n + 1)).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    dsimp only [I, W]
    simp only [Q, Z, weight, H, switchingIntegrand, hindex, hindex',
      show Fin.last (n + 1) = (Fin.last n).succ from rfl,
      jump_firstJumpEquiv, ← add_assoc]
    rfl
  have hright : (∫ η, switchingIntegrand k (x + t) y (η, γ)
      ∂Q (upperModel M A hA hb) y k) = I ⟨n - k.val, rfl⟩ := by
    rfl
  exact hleft.trans ((congrArg I (Subtype.ext hd)).trans hright.symm)

/-- At the same level, switching gives the starting separation. On the
diagonal replica exchange makes the integral zero;
Z, `eq:same-level-sign-identification`, R, `quen_c`. -/
theorem same_level_switching {β : PositiveReal} {n : ℕ} (M : Model β n)
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x y : ℝ) :
    Integrable (switchingIntegrand 0 x y) ((Q M y 0).prod (Q M x 0)) ∧
    (∫ z, switchingIntegrand 0 x y z ∂(Q M y 0).prod (Q M x 0)) =
      Real.sign (y - x) := by
  refine ⟨(switching_integrabilities M 0 x y).1, ?_⟩
  have hform (z : JumpTimes n × JumpTimes n) :
      switchingIntegrand 0 x y z = bulkSign n y x z + terminalSign n y x z := by
    simp only [switchingIntegrand, Fin.val_zero, Nat.sub_zero, zero_add,
      bulkSign, terminalSign]
    rfl
  by_cases hne : y ≠ x
  · exact (integral_congr_ae (Eventually.of_forall hform)).trans
      (quen_c M A hA hb y x hne).2
  · have hy : y = x := not_ne_iff.mp hne
    subst y
    let q : Measure (JumpTimes n) := Q M x 0
    have : IsProbabilityMeasure q := (Q_probability M x 0).2
    have hswap (z : JumpTimes n × JumpTimes n) :
        switchingIntegrand 0 x x z.swap = -switchingIntegrand 0 x x z := by
      rw [hform, hform]
      unfold bulkSign terminalSign
      rw [neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => fourSign_antisymm _ _ _ _
      · change Real.sign (x + jump z.2 (Fin.last n) - (x + jump z.1 (Fin.last n))) = _
        rw [← neg_sub, Real.sign_neg]
    have hs := integral_prod_swap (μ := q) (ν := q)
      (switchingIntegrand (0 : Fin (n + 1)) x x)
    have he : (∫ z, switchingIntegrand 0 x x z ∂(Q M x 0).prod (Q M x 0)) =
        -(∫ z, switchingIntegrand 0 x x z ∂(Q M x 0).prod (Q M x 0)) := by
      change (∫ z, switchingIntegrand 0 x x z ∂q.prod q) =
        -(∫ z, switchingIntegrand 0 x x z ∂q.prod q)
      calc
        _ = ∫ z, switchingIntegrand 0 x x z.swap ∂q.prod q := hs.symm
        _ = _ := by simp_rw [hswap]; exact integral_neg _
    rw [sub_self, Real.sign_zero]
    linarith only [he]

private theorem measurable_average {n : ℕ} (k : Fin (n + 1)) (x y : ℝ)
    (μ : Measure (JumpTimes (n - k.val))) [IsProbabilityMeasure μ] :
    (∀ p : ℝ × JumpTimes n,
      Integrable (fun η => switchingIntegrand k (x + p.1) y (η, p.2)) μ) ∧
    Measurable (fun p : ℝ × JumpTimes n =>
      ∫ η, switchingIntegrand k (x + p.1) y (η, p.2) ∂μ) := by
  refine ⟨fun p => switching_section_integrable k (x + p.1) y p.2 μ, ?_⟩
  have he : Measurable (fun p : (ℝ × JumpTimes n) × JumpTimes (n - k.val) =>
      (x + p.1.1, (p.2, p.1.2))) :=
    (measurable_const.add (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hm := (measurable_switchingIntegrand (n := n) k y).comp he
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem terminal_switching {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x y : ℝ) :
    Integrable (switchingIntegrand (Fin.last n) x y)
      ((Q M y (Fin.last n)).prod (Q M x 0)) ∧
    Integrable (fun γ => Real.sign (y - x - jump γ (Fin.last n))) (Q M x 0) ∧
    (∫ z, switchingIntegrand (Fin.last n) x y z
      ∂(Q M y (Fin.last n)).prod (Q M x 0)) =
      ∫ γ, Real.sign (y - x - jump γ (Fin.last n)) ∂Q M x 0 := by
  obtain ⟨hleftI, hrightI⟩ := switching_integrabilities M (Fin.last n) x y
  refine ⟨hleftI, hrightI, ?_⟩
  let μ : Measure (JumpTimes (n - (Fin.last n).val)) := Q M y (Fin.last n)
  let ν : Measure (JumpTimes n) := Q M x 0
  have : IsProbabilityMeasure μ := (Q_probability M y (Fin.last n)).2
  have : IsProbabilityMeasure ν := (Q_probability M x 0).2
  have hi := switching_integrable (Fin.last n) x y μ ν
  have hμ : μ = Measure.dirac (fun _ => 0) := (terminal_level_provider M y).2.2
  -- The upper path is a point mass, and its common bulk-level sum is empty.
  have hpoint (γ : JumpTimes n) :
      switchingIntegrand (Fin.last n) x y ((fun _ => 0), γ) =
        Real.sign (y - x - jump γ (Fin.last n)) := by
    unfold switchingIntegrand
    have hsum : (∑ j : Fin (n - (Fin.last n).val),
        fourSign (y + jump (fun _ => 0) j.castSucc) (y + jump (fun _ => 0) j.succ)
          (x + jump γ ⟨(Fin.last n).val + j.val, by omega⟩)
          (x + jump γ ⟨(Fin.last n).val + j.val + 1, by omega⟩)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hj := j.isLt
      simp only [Fin.val_last, Nat.sub_self] at hj
      omega
    have hz : jump (fun _ : Fin (n - (Fin.last n).val) => (0 : ℝ))
        (Fin.last (n - (Fin.last n).val)) = 0 := by
      unfold jump
      split <;> rfl
    rw [hsum, zero_add, hz, add_zero]
    congr 1
    ring
  change (∫ z, switchingIntegrand (Fin.last n) x y z ∂μ.prod ν) =
    ∫ γ : JumpTimes n, Real.sign (y - x - jump γ (Fin.last n)) ∂ν
  rw [integral_prod _ hi, hμ, integral_dirac]
  exact integral_congr_ae (Eventually.of_forall hpoint)

/-- Conditioning on the lower prefix reduces the mixed-level switching
observable to the sign of the entrance separation;
Z, `eq:mixed-sign-identification`, R, `sw_prime`, `sw_postp`, `quen_c`. -/
theorem integral_switching (β : PositiveReal) (n : ℕ) :
    ∀ (M : Model β n) (A : ℝ) (_hA : 0 ≤ A)
      (_hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
      (k : Fin (n + 1)) (x y : ℝ),
    Integrable (switchingIntegrand k x y) ((Q M y k).prod (Q M x 0)) ∧
    Integrable (fun γ => Real.sign (y - x - jump γ k)) (Q M x 0) ∧
    (∫ z, switchingIntegrand k x y z ∂(Q M y k).prod (Q M x 0)) =
      ∫ γ, Real.sign (y - x - jump γ k) ∂Q M x 0 := by
  induction n with
  | zero =>
      intro M _A _hA _hb k x y
      have hk : k = 0 := Fin.ext (by have := k.isLt; change k.val = 0; omega)
      subst k
      exact terminal_switching M x y
  | succ n ih =>
      intro M A hA hb k x y
      obtain ⟨hleftI, hrightI⟩ := switching_integrabilities M k x y
      refine ⟨hleftI, hrightI, ?_⟩
      by_cases hterminal : k = Fin.last (n + 1)
      · subst k
        exact (terminal_switching M x y).2.2
      · refine Fin.cases ?_ (fun k => ?_) k
        · let ν : Measure (JumpTimes (n + 1)) := Q M x 0
          have : IsProbabilityMeasure ν := (Q_probability M x 0).2
          rw [(same_level_switching M A hA hb x y).2]
          change Real.sign (y - x) = ∫ γ : JumpTimes (n + 1),
            Real.sign (y - x - jump γ 0) ∂ν
          simp only [jump_zero, sub_zero, integral_const, probReal_univ, one_smul]
        · let U := upperModel M A hA hb
          let μ : Measure (JumpTimes (n - k.val)) := Q U y k
          let μ' : Measure (JumpTimes (n + 1 - k.succ.val)) := Q M y k.succ
          let ν : Measure (JumpTimes (n + 1)) := Q M x 0
          have : IsProbabilityMeasure μ := (Q_probability U y k).2
          have : IsProbabilityMeasure μ' := (Q_probability M y k.succ).2
          have : IsProbabilityMeasure ν := (Q_probability M x 0).2
          -- Absolute integrability permits exchanging the two replicas.
          have hi := switching_integrable k.succ x y μ' ν
          let f : ℝ × JumpTimes n → ℝ := fun p =>
            ∫ η, switchingIntegrand k (x + p.1) y (η, p.2) ∂μ
          have hf : Measurable f := (measurable_average k x y μ).2
          have hfbound (p : ℝ × JumpTimes n) : |f p| ≤ 4 * (n - k.val : ℕ) + 1 := by
            have h := norm_integral_le_of_norm_le_const (μ := μ)
              (f := fun η => switchingIntegrand k (x + p.1) y (η, p.2))
              (C := 4 * (n - k.val : ℕ) + 1)
              (Eventually.of_forall fun η => (switching_bound k (x + p.1) y (η, p.2) :
                ‖switchingIntegrand k (x + p.1) y (η, p.2)‖ ≤ _))
            simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
          -- Peel one jump; iteration of this step conditions on the whole prefix.
          have hd := first_jump_signed_disintegration M A hA hb x f hf
            (4 * (n - k.val : ℕ) + 1) hfbound
          have hpeel (γ : JumpTimes (n + 1)) : f ((firstJumpEquiv n).symm γ) =
              ∫ η, switchingIntegrand k.succ x y (η, γ) ∂μ' := by
            obtain ⟨p, rfl⟩ := (firstJumpEquiv n).surjective γ
            simp only [MeasurableEquiv.symm_apply_apply]
            dsimp only [f]
            exact (upper_integral_succ M A hA hb k x y p.1 p.2).2.2.symm
          have hcondition :
              (∫ z, switchingIntegrand k.succ x y z ∂μ'.prod ν) =
                ∫ t, (∫ γ, f (t, γ) ∂Q U (x + t) 0)
                  ∂firstJumpLaw M A hA hb x := by
            rw [integral_prod_symm _ hi]
            simp_rw [← hpeel]
            exact hd.2.2.2
          -- The two remaining tails have the same upper environment.
          have htail (t : ℝ) : (∫ γ, f (t, γ) ∂Q U (x + t) 0) =
              ∫ γ, Real.sign (y - (x + t) - jump γ k) ∂Q U (x + t) 0 := by
            let qt : Measure (JumpTimes n) := Q U (x + t) 0
            have : IsProbabilityMeasure qt := (Q_probability U (x + t) 0).2
            have hi' := switching_integrable k (x + t) y μ qt
            exact (integral_prod_symm _ hi').symm.trans
              (ih U A hA (fun i u => hb i.succ u) k (x + t) y).2.2
          -- Disintegrate the entrance sign with the identical first-jump law.
          let g : ℝ × JumpTimes n → ℝ := fun p =>
            Real.sign (y - (x + p.1) - jump p.2 k)
          have hg : Measurable g := measurable_real_sign.comp
            ((measurable_const.sub (measurable_const.add measurable_fst)).sub
              ((measurable_jump k).comp measurable_snd))
          have hs := first_jump_signed_disintegration M A hA hb x g hg 1
            (fun p => abs_real_sign_le_one _)
          have hsign (γ : JumpTimes (n + 1)) : g ((firstJumpEquiv n).symm γ) =
              Real.sign (y - x - jump γ k.succ) := by
            obtain ⟨p, rfl⟩ := (firstJumpEquiv n).surjective γ
            rcases p with ⟨t, γ⟩
            simp only [MeasurableEquiv.symm_apply_apply, g, jump_firstJumpEquiv]
            congr 1
            ring
          calc
            _ = _ := hcondition
            _ = ∫ t, (∫ γ, g (t, γ) ∂Q U (x + t) 0)
                ∂firstJumpLaw M A hA hb x := by simp_rw [htail]; rfl
            _ = ∫ γ, g ((firstJumpEquiv n).symm γ) ∂ν := hs.2.2.2.symm
            _ = _ := by simp_rw [hsign]; rfl

end PathLaws.StationaryOCY.BF.MixedSign
