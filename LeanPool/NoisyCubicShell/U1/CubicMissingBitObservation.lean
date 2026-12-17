/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicMissingBitRate

/-! # Cubic Missing Bit Observation -/

@[expose] public section

namespace U1.Chi

open Finset U1.OpenFace

noncomputable section

/-- Readout on distinct indices preserves the actual independent detector product. -/
theorem physicalDetectorMass_embedding_expectation {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (j : V → W) (hj : Function.Injective j) (δ : ℝ)
    (f : (V → Bool) → ℝ) :
    (∑ e, physicalDetectorMass δ e * f e) =
      ∑ e : W → Bool, physicalDetectorMass δ e * f (e ∘ j) :=
  by
  classical
  let U := (Set.range j)ᶜ
  let uFintype : Fintype U := Fintype.ofFinite U
  let i : V ⊕ U ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective j hj) (Equiv.refl U)).trans
      (Equiv.sumCompl (· ∈ Set.range j))
  let E : ((V → Bool) × (U → Bool)) ≃ (W → Bool) :=
    (Equiv.sumPiEquivProdPi (fun _ : V ⊕ U => Bool)).symm.trans
      (Equiv.piCongrLeft (fun _ => Bool) i)
  have hL (a : (V → Bool) × (U → Bool)) (x : V) : E a (j x) = a.1 x :=
    by
    change E a (i (Sum.inl x)) = a.1 x
    exact Equiv.piCongrLeft_sumInl (fun _ => Bool) i a.1 a.2 x
  have hR (a : (V → Bool) × (U → Bool)) (x : U) : E a (i (Sum.inr x)) = a.2 x :=
    Equiv.piCongrLeft_sumInr (fun _ => Bool) i a.1 a.2 x
  have hprod (a : (V → Bool) × (U → Bool)) :
    physicalDetectorMass δ (E a) = physicalDetectorMass δ a.1 * physicalDetectorMass δ a.2 :=
    by
    unfold physicalDetectorMass
    rw [← i.prod_comp (fun x => bsc δ (E a x)), Fintype.prod_sum_type]
    simp only [show ∀ x, E a (i (Sum.inl x)) = a.1 x from hL a, hR]
  rw [←
    Fintype.sum_equiv E
      (fun a => physicalDetectorMass δ a.1 * physicalDetectorMass δ a.2 * f a.1)
      (fun e => physicalDetectorMass δ e * f (e ∘ j))
      (fun a => by rw [hprod, show E a ∘ j = a.1 from funext (hL a)]),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  symm
  calc
    _ = ∑ b : U → Bool, physicalDetectorMass δ b * (physicalDetectorMass δ a * f a) :=
      sum_congr rfl fun b _ => by ring
    _ = _ := by rw [← sum_mul, physicalDetectorMass_total, one_mul]

private theorem spinDataProduct_expectation {A A' B B' : Type*} [Fintype A] [Fintype A']
    [Fintype B] [Fintype B'] (P : A → ℝ) (P' : A' → ℝ) (Q : B → ℝ) (Q' : B' → ℝ) (r : A' → A)
    (s : B' → B) (hP : ∀ f : A → ℝ, (∑ a, P a * f a) = ∑ a', P' a' * f (r a'))
    (hQ : ∀ f : B → ℝ, (∑ b, Q b * f b) = ∑ b', Q' b' * f (s b')) (f : A × B → ℝ) :
    (∑ z, spinDataProduct P Q z * f z) =
      ∑ z', spinDataProduct P' Q' z' * f (r z'.1, s z'.2) :=
  by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [spinDataProduct, mul_assoc, ← mul_sum]
  rw [hP]
  apply sum_congr rfl
  intro a _
  rw [hQ]

/-- The actual noisy reading uses only the original three additive contributions. -/
def missingBitRead {Z W : Type*} (Q : Z → Site) (a : W → Z) (C : RF →+ Bit) (h : Z → Bit)
    (e : W → Bool) : W → Bit := fun i => C (siteM (Q (a i))) + h (a i) + detectorBit (e i)

private theorem sum_complete_carrier (X : Type*) (i j : Fintype X) (f : X → ℝ) :
    @Finset.sum X ℝ _ (@univ X i) f = @Finset.sum X ℝ _ (@univ X j) f :=
  by
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  exact ⟨fun _ => @mem_univ X j x, fun _ => @mem_univ X i x⟩

private theorem bitRisk_indicator {X : Type*} [Fintype X] (μ : X → ℝ)
    (decision target : X → Bit) :
    bitRisk μ decision target = ∑ x, μ x * (if decision x ≠ target x then 1 else 0) := by
  classical
  unfold bitRisk finiteEventMass
  exact sum_congr rfl fun x _ => by by_cases h : decision x ≠ target x <;> simp [h]

/-- Each coordinate of the native decoder's word is a literal read in the larger
observation, with the same selected heat and independent detector laws. -/
theorem missingBitRead_risk {Z W : Type*} [Fintype Z] [Fintype W] [DecidableEq Z]
    [DecidableEq W] {t K : ℕ} (n : ℕ) (p : Site) (Q : Z → Site) (a : W → Z)
    (j : MissingBitLeaf t K → W) (hj : ∀ i, Q (a (j i)) = missingBitLeafSite n p i) (u : ℝ)
    (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) (C : RF →+ Bit) :
    bitRisk (spinDataProduct (selectedThermalAtom u hu hs Q) (physicalDetectorMass δ))
        (fun x => missingBitDecode (missingBitRead Q a C x.1 x.2 ∘ j))
        (fun _ => C (siteM p)) =
      bitRisk
        (spinDataProduct (selectedThermalAtom u hu hs (@missingBitLeafSite t K n p))
          (physicalDetectorMass δ))
        (fun x => missingBitDecode (missingBitActualRead C n p x.1 x.2))
        (fun _ => C (siteM p)) :=
  by
  have hq : Q ∘ a ∘ j = @missingBitLeafSite t K n p := funext hj
  have hj' : Function.Injective j := by
    intro i i' hh
    apply missingBitLeafSite_injective n p
    rw [← hj, ← hj, hh]
  have hT (F : (MissingBitLeaf t K → Bit) → ℝ) :
    (∑ h, selectedThermalAtom u hu hs (Q ∘ a ∘ j) h * F h) =
      ∑ h, selectedThermalAtom u hu hs Q h * F (h ∘ a ∘ j) :=
    (sum_complete_carrier _ _ _ _).trans
      ((selectedThermalAtom_pullback u hu hs Q (a ∘ j) F).trans
        (sum_complete_carrier _ _ _ _))
  let f (x : (MissingBitLeaf t K → Bit) × (MissingBitLeaf t K → Bool)) : ℝ :=
    if missingBitDecode (missingBitActualRead C n p x.1 x.2) ≠ C (siteM p) then 1 else 0
  have hf :=
    spinDataProduct_expectation (selectedThermalAtom u hu hs (Q ∘ a ∘ j))
      (selectedThermalAtom u hu hs Q) (physicalDetectorMass δ) (physicalDetectorMass δ)
      (fun h => h ∘ a ∘ j) (fun e => e ∘ j) hT
      (physicalDetectorMass_embedding_expectation j hj' δ) f
  rw [hq] at hf
  have hread (h : Z → Bit) (e : W → Bool) :
    missingBitActualRead C n p (h ∘ a ∘ j) (e ∘ j) = missingBitRead Q a C h e ∘ j :=
    by
    funext i
    simp only [missingBitActualRead, missingBitRead, Function.comp_apply, hj, add_assoc]
  rw [bitRisk_indicator, bitRisk_indicator]
  symm
  refine hf.trans ?_
  exact sum_congr rfl fun x _ => by dsimp [f]; rw [hread]

/-- The northeast horizontal square through the anchor, omitting the anchor itself. -/
def missingBitNortheastSquare (p : Site) (s : ℕ) (q : Site) : Prop :=
  p.1 ≤ q.1 ∧ q.1 ≤ p.1 + s ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + s ∧ q.2.2 = p.2.2 ∧ q ≠ p

theorem missingBitLeafSite_ne_anchor {t K : ℕ} (n : ℕ) (p : Site) (i : MissingBitLeaf t K) :
    missingBitLeafSite n p i ≠ p :=
  by
  rcases i with ⟨j, a, k, b⟩
  have htop : 0 < missingBitTopScale K j := by unfold missingBitTopScale; positivity
  intro h
  cases a <;> cases b
  · have hx := congrArg Prod.fst h
    change
      p.1 + (2 ^ n : ℤ) * (missingBitTopScale K j + missingBitInnerScale k : ℕ) = p.1 at hx
    have hp : 0 < (2 ^ n : ℤ) * (missingBitTopScale K j + missingBitInnerScale k : ℕ) :=
      mul_pos (by positivity) (by exact_mod_cast (Nat.add_pos_left htop _))
    omega
  · have hx := congrArg Prod.fst h
    change p.1 + (2 ^ n : ℤ) * (missingBitTopScale K j : ℕ) = p.1 at hx
    have hp : 0 < (2 ^ n : ℤ) * (missingBitTopScale K j : ℕ) :=
      mul_pos (by positivity) (by exact_mod_cast htop)
    omega
  · have hy := congrArg (fun q : Site => q.2.1) h
    change p.2.1 + (2 ^ n : ℤ) * (missingBitTopScale K j : ℕ) = p.2.1 at hy
    have hp : 0 < (2 ^ n : ℤ) * (missingBitTopScale K j : ℕ) :=
      mul_pos (by positivity) (by exact_mod_cast htop)
    omega
  · have hy := congrArg (fun q : Site => q.2.1) h
    change
      p.2.1 + (2 ^ n : ℤ) * (missingBitTopScale K j + missingBitInnerScale k : ℕ) =
        p.2.1 at hy
    have hp : 0 < (2 ^ n : ℤ) * (missingBitTopScale K j + missingBitInnerScale k : ℕ) :=
      mul_pos (by positivity) (by exact_mod_cast (Nat.add_pos_left htop _))
    omega

/-- For a fixed selected temperature and detector, every requested polynomial
rate is attained by one deterministic observation rule per available square.
The same rule and bound work for every clean ground character. -/
theorem missingBitObservation_polynomial (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ D : ℝ,
      0 < D ∧
        ∀ {Z W : Type} [Fintype Z] [Fintype W] [DecidableEq Z] [DecidableEq W] (Q : Z → Site)
          (a : W → Z) (p : Site) (l : ℕ),
          (∀ q, missingBitNortheastSquare p (l / 2) q → ∃ w, Q (a w) = q) →
            ∃ decode : (W → Bit) → Bit,
              ∀ C : RF →+ Bit,
                bitRisk
                    (spinDataProduct (selectedThermalAtom u hu hs Q) (physicalDetectorMass δ))
                    (fun x => decode (missingBitRead Q a C x.1 x.2)) (fun _ => C (siteM p)) ≤
                  D / (1 + (l : ℝ)) ^ k :=
  by
  let m := 1 - 2 * (157464 * u / (1 - 157464 * u))
  let c := ((m * δ) ^ 2) ^ 2 / 8
  have hm : 0 < m := selectedThermalBiasLower_pos u hs
  have hc : 0 < c := by positivity
  obtain ⟨K, L, hK, _, A, hA, hpoly⟩ :=
    missingBitEnvelope_polynomial (629856 * u) c (by positivity) hs hc k
  let D := A + (1 + (L : ℝ)) ^ k
  have hD : 0 < D := by positivity
  refine ⟨D, hD, ?_⟩
  intro Z W _ _ _ _ Q a p l hcover
  by_cases hlarge : L ≤ l
  · obtain ⟨t, n, M, hfit, hM, hbound⟩ := hpoly l hlarge
    have hleaf (i : MissingBitLeaf t K) :
      missingBitNortheastSquare p (l / 2) (missingBitLeafSite n p i) :=
      by
      obtain ⟨hx₀, hx₁, hy₀, hy₁, hz⟩ := missingBitLeafSite_bounds n p i
      have hf : ((2 * missingBitMaxTop n K t : ℕ) : ℤ) ≤ ((l / 2 : ℕ) : ℤ) := by
        exact_mod_cast hfit
      exact
        ⟨hx₀, hx₁.trans (add_le_add_right hf _), hy₀, hy₁.trans (add_le_add_right hf _), hz,
          missingBitLeafSite_ne_anchor n p i⟩
    choose j hj using fun i => hcover _ (hleaf i)
    refine ⟨fun y => missingBitDecode (y ∘ j), ?_⟩
    intro C
    rw [missingBitRead_risk n p Q a j hj u hu hs δ C]
    have hrate := missingBitDecode_selected_error (J := t) hK C n p M hM u hu hs δ hδ₀.le hδ₁
    change
      _ ≤
        (2 : ℝ) ^ t * (2 * Real.exp (-((m * δ) ^ 2) ^ 2 * (K : ℝ) / 8)) ^ ((t + 1) / 2) +
          (4 * (K : ℝ) * t) * ((629856 * u) ^ M / (1 - 629856 * u)) at hrate
    rw [show -((m * δ) ^ 2) ^ 2 * (K : ℝ) / 8 = -c * (K : ℝ) by dsimp [c]; ring] at hrate
    exact
      (hrate.trans hbound).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · refine ⟨fun _ => 0, ?_⟩
    intro C
    have htotal :=
      spinDataProduct_total (selectedThermalAtom u hu hs Q) (physicalDetectorMass (W := W) δ)
        ((sum_complete_carrier _ _ _ _).trans (selectedThermalAtom_total u hu hs Q))
        (physicalDetectorMass_total δ)
    have hnonneg :=
      spinDataProduct_nonneg (selectedThermalAtom u hu hs Q) (physicalDetectorMass (W := W) δ)
        (selectedThermalAtom_nonneg u hu hs Q) (physicalDetectorMass_nonneg δ hδ₀.le hδ₁)
    refine (finiteEventMass_le_one_of_total _ hnonneg htotal _).trans ?_
    apply (le_div_iff₀ (by positivity : 0 < (1 + (l : ℝ)) ^ k)).2
    rw [one_mul]
    have hcast : (l : ℝ) ≤ L := by exact_mod_cast (show l ≤ L by omega)
    calc
      _ ≤ (1 + (L : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) (by linarith only [hcast]) _
      _ ≤ D := by dsimp [D]; linarith only [hA]

/-- Restricting the native physical shell word gives the same noisy reading on
each selected observation coordinate. -/
theorem missingBitRead_eq_shell {Z W : Type*} {R : ℕ} (Q : Z → Site) (a : ↥(sites R) → Z)
    (hQ : ∀ i, Q (a i) = i.val) (j : W → ↥(sites R)) (C : RF →+ Bit) (h : Z → Bit)
    (e : ↥(sites R) → Bool) :
    missingBitRead Q (a ∘ j) C h (e ∘ j) = selectedShellOutput C (h ∘ a) e ∘ j :=
  by
  funext i
  simp only [missingBitRead, selectedShellOutput, Function.comp_apply, hQ]

private theorem bitRisk_push_carrier {X Y : Type*} (i j : Fintype X) [Fintype Y] (μ : X → ℝ)
    (read : X → Y) (decision : Y → Bit) (b : Bit) :
    bitRisk (@pushFiniteMass X Y i μ read) decision (fun _ => b) =
      @bitRisk X j μ (decision ∘ read) (fun _ => b) :=
  by
  classical
    calc
    _ = @finiteEventMass X i μ (fun x => decision (read x) ≠ b) :=
      @finiteEventMass_push X Y i _ μ read (fun y => decision y ≠ b)
    _ = _ := sum_complete_carrier _ _ _ _

/-- A decision on distinct recorded shell sites has the same risk under the
full physical shell law and under the exact restricted detector law. -/
theorem missingBitRead_shell_risk {Z W : Type*} [Fintype Z] [Fintype W] [DecidableEq Z]
    [DecidableEq W] {R : ℕ} (Q : Z → Site) (a : ↥(sites R) → Z) (hQ : ∀ i, Q (a i) = i.val)
    (j : W → ↥(sites R)) (hj : Function.Injective j) (decode : (W → Bit) → Bit) (u : ℝ)
    (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) (C : RF →+ Bit) (p : Site) :
    bitRisk (selectedShellMass Q a u hu hs δ C) (fun y => decode (y ∘ j))
        (fun _ => C (siteM p)) =
      bitRisk (spinDataProduct (selectedThermalAtom u hu hs Q) (physicalDetectorMass δ))
        (fun x => decode (missingBitRead Q (a ∘ j) C x.1 x.2)) (fun _ => C (siteM p)) :=
  by
  let T := selectedThermalAtom u hu hs Q
  let F (x : (Z → Bit) × (W → Bool)) : ℝ :=
    if decode (missingBitRead Q (a ∘ j) C x.1 x.2) ≠ C (siteM p) then 1 else 0
  have hpush :
    bitRisk (selectedShellMass Q a u hu hs δ C) (fun y => decode (y ∘ j))
        (fun _ => C (siteM p)) =
      bitRisk (spinDataProduct T (physicalDetectorMass δ))
        (fun x => decode (selectedShellOutput C (x.1 ∘ a) x.2 ∘ j)) (fun _ => C (siteM p)) :=
    by
    unfold selectedShellMass
    exact bitRisk_push_carrier _ _ _ _ _ _
  rw [hpush]
  rw [bitRisk_indicator, bitRisk_indicator]
  symm
  refine
    (spinDataProduct_expectation T T (physicalDetectorMass δ) (physicalDetectorMass δ) id
          (fun e => e ∘ j) (fun _ => rfl) (physicalDetectorMass_embedding_expectation j hj δ)
          F).trans
      ?_
  exact
    sum_congr rfl fun x _ => by
      dsimp [F]
      rw [missingBitRead_eq_shell Q a hQ]

end
end U1.Chi
