/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Geometry
public import LeanPool.DuguePowerDomains.Dugue.Necessity

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# Positive scalar powers

The necessity uses the characteristic-function limit theorem. Sufficiency is
reduced explicitly to joint realization in dimension one.
-/

open Set MeasureTheory

noncomputable section

namespace Dugue

/-- Joint realization statement for a fixed number of component laws. -/
def DugueJoint (d : ℕ) : Prop :=
  ∀ S : Set (Fin d → ℝ), IsClosed S →
    (∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S) → 0 ∈ S →
    (∀ i : Fin d, Pi.single i 1 ∈ S) → S ⊆ Ici 0 →
    ∃ F : LogFamily d, F.Positive ∧ F.orthantDomain = S

/-- Strictly positive scalar powers using a continuous logarithm fixed at zero. -/
def scalarDomain (F : LogFamily 1) : Set ℝ :=
  {t | 0 < t ∧ IsCharacteristic (fun u => Complex.exp ((t : ℂ) * F.logCF 0 u))}

/-- Closed relative to the strictly positive half-line, additive, containing one. -/
def ScalarAdmissible (S : Set ℝ) : Prop :=
  S ⊆ Ioi 0 ∧ IsClosed ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' S) ∧
    (∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S) ∧ 1 ∈ S

/-- Internal component of the Dugué power-domain formalization. -/
def singleParam (t : ℝ) : Fin 1 → ℝ := fun _ => t

private theorem singleParam_continuous : Continuous singleParam :=
  continuous_pi fun _ => continuous_id

private theorem power_single (F : LogFamily 1) (t : ℝ) :
    F.power (singleParam t) = fun u => Complex.exp ((t : ℂ) * F.logCF 0 u) := by
  funext u
  simp [LogFamily.power, LogFamily.logPower, singleParam]

private theorem scalarDomain_eq (F : LogFamily 1) :
    scalarDomain F = Ioi 0 ∩ singleParam ⁻¹' F.orthantDomain := by
  ext t
  change (0 < t ∧ _) ↔ 0 < t ∧ IsCharacteristic (F.power (singleParam t)) ∧ 0 ≤ singleParam t
  rw [power_single]
  exact ⟨fun h => ⟨h.1, h.2, fun _ => h.1.le⟩, fun h => ⟨h.1, h.2.1⟩⟩

theorem scalar_necessity (F : LogFamily 1) : ScalarAdmissible (scalarDomain F) := by
  rw [scalarDomain_eq]
  refine ⟨inter_subset_left, ?_, ?_, ?_⟩
  · have he : (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' (Ioi 0 ∩ singleParam ⁻¹' F.orthantDomain) =
        (fun x : Ioi (0 : ℝ) => singleParam x) ⁻¹' F.orthantDomain := by
      ext x
      exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
    rw [he]
    exact F.orthantDomain_closed.preimage (singleParam_continuous.comp continuous_subtypeVal)
  · intro x y hx hy
    exact ⟨show 0 < x + y from add_pos (show 0 < x from hx.1) hy.1,
      F.orthantDomain_add (s := singleParam x) (t := singleParam y) hx.2 hy.2⟩
  · have he : singleParam 1 = Pi.single 0 1 := by
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      simp [singleParam]
    exact ⟨show (0 : ℝ) < 1 from zero_lt_one,
      show singleParam 1 ∈ F.orthantDomain from he.symm ▸ F.orthantDomain_basis 0⟩

/-- Adjoining zero closes precisely the missing boundary of the positive axis. -/
theorem ScalarAdmissible.insert_zero_closed {S : Set ℝ} (h : ScalarAdmissible S) :
    IsClosed (insert 0 S) := by
  obtain ⟨C, hc, he⟩ := isClosed_induced_iff.mp h.2.1
  have hiff (x : ℝ) (hx : 0 < x) : x ∈ C ↔ x ∈ S :=
    Set.ext_iff.mp he ⟨x, hx⟩
  have heq : insert 0 S = insert 0 (C ∩ Ici 0) := by
    ext x
    simp only [mem_insert_iff, mem_inter_iff, mem_Ici]
    constructor
    · rintro (rfl | hs)
      · exact Or.inl rfl
      have hx : 0 < x := h.1 hs
      exact Or.inr ⟨(hiff x hx).mpr hs, hx.le⟩
    · rintro (rfl | ⟨hx, hx0⟩)
      · exact Or.inl rfl
      rcases hx0.eq_or_lt with he0 | hp
      · exact Or.inl he0.symm
      · exact Or.inr ((hiff x hp).mp hx)
  rw [heq]
  rw [Set.insert_eq]
  exact isClosed_singleton.union (hc.inter isClosed_Ici)

theorem ScalarAdmissible.insert_zero_add {S : Set ℝ} (h : ScalarAdmissible S)
    {x y : ℝ} (hx : x ∈ insert 0 S) (hy : y ∈ insert 0 S) : x + y ∈ insert 0 S := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · simp [hx]
  exact mem_insert_of_mem _ (h.2.2.1 hx hy)

/-- The positive scalar problem, conditional only in the realization direction. -/
theorem scalar_iff (joint : DugueJoint 1) (S : Set ℝ) :
    (∃ F : LogFamily 1, F.Positive ∧ scalarDomain F = S) ↔ ScalarAdmissible S := by
  constructor
  · rintro ⟨F, _, rfl⟩
    exact scalar_necessity F
  intro h
  let A := (fun x : Fin 1 → ℝ => x 0) ⁻¹' insert 0 S
  have hc : IsClosed A := h.insert_zero_closed.preimage (continuous_apply 0)
  have ha : ∀ ⦃x y⦄, x ∈ A → y ∈ A → x + y ∈ A :=
    fun {_ _} hx hy => h.insert_zero_add hx hy
  have h0 : 0 ∈ A := mem_insert _ _
  have hb (i : Fin 1) : Pi.single i 1 ∈ A := by
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [A, hi] using h.2.2.2
  have hp : A ⊆ Ici 0 := by
    intro x hx i
    have hi : i = 0 := Subsingleton.elim _ _
    change 0 ≤ x i
    rw [hi]
    rcases (show x 0 ∈ insert 0 S from hx) with hz | hs
    · exact le_of_eq hz.symm
    · exact (show 0 < x 0 from h.1 hs).le
  obtain ⟨F, hf, he⟩ := joint A hc ha h0 hb hp
  refine ⟨F, hf, ?_⟩
  rw [scalarDomain_eq, he]
  ext t
  change 0 < t ∧ t ∈ insert 0 S ↔ t ∈ S
  exact ⟨fun ⟨ht, hmem⟩ => hmem.resolve_left ht.ne', fun ht => ⟨h.1 ht, Or.inr ht⟩⟩

theorem scalar_iff_general (joint : DugueJoint 1) (S : Set ℝ) :
    (∃ F : LogFamily 1, scalarDomain F = S) ↔ ScalarAdmissible S := by
  constructor
  · rintro ⟨F, rfl⟩
    exact scalar_necessity F
  · intro h
    obtain ⟨F, _, he⟩ := (scalar_iff joint S).mpr h
    exact ⟨F, he⟩

/-- Formulation in terms of a law alone. The lift is unique whenever it exists. -/
def lawPowers (μ : ProbabilityMeasure ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ L : ℝ → ℂ, Continuous L ∧ L 0 = 0 ∧
    (∀ u, Complex.exp (L u) = charFun (μ : Measure ℝ) u) ∧
    IsCharacteristic (fun u => Complex.exp ((t : ℂ) * L u))}

theorem lawPowers_eq (F : LogFamily 1) : lawPowers (F.law 0) = scalarDomain F := by
  ext t
  constructor
  · rintro ⟨ht, L, hL, h0, he, hp⟩
    have heq := normalized_log_unique hL (F.continuous_logCF 0)
      (h0.trans (F.logCF_zero 0).symm) (fun u => (he u).trans (F.exp_logCF 0 u).symm)
    subst L
    exact ⟨ht, hp⟩
  · rintro ⟨ht, hp⟩
    exact ⟨ht, F.logCF 0, F.continuous_logCF 0, F.logCF_zero 0, F.exp_logCF 0, hp⟩

theorem lawPowers_admissible (μ : ProbabilityMeasure ℝ)
    (hn : ∀ u, charFun (μ : Measure ℝ) u ≠ 0) : ScalarAdmissible (lawPowers μ) := by
  obtain ⟨F, he⟩ := exists_logFamily (fun _ : Fin 1 => μ) (fun _ => hn)
  have hs := scalar_necessity F
  rw [← lawPowers_eq, he] at hs
  exact hs

/-- The scalar equivalence with no preselected continuous logarithm in the
statement about probability laws. -/
theorem scalar_law_iff (joint : DugueJoint 1) (S : Set ℝ) :
    (∃ μ : ProbabilityMeasure ℝ, (∀ u, charFun (μ : Measure ℝ) u ≠ 0) ∧ lawPowers μ = S) ↔
      ScalarAdmissible S := by
  constructor
  · rintro ⟨μ, hn, rfl⟩
    exact lawPowers_admissible μ hn
  · intro h
    obtain ⟨F, _, he⟩ := (scalar_iff joint S).mpr h
    exact ⟨F.law 0, F.nonvanishing 0, (lawPowers_eq F).trans he⟩

end Dugue
