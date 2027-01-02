/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.SphereGCD

/-!
# The case of two common zeros and sharpness in each degree
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Angular.Cartesian
open Angular (Coeff mode wave radialPart harmonic q)
variable {n : ℕ} {f g : Form} {z : Sphere}

theorem order_range (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0) :
    0 < localOrder f z ∧ localOrder f z ≤ n := by
  have hF := frame_harmonic frames z hf
  obtain ⟨A, hA⟩ := represents_of_zero hF (by rwa [frame_value])
  obtain ⟨j, hj⟩ := first_exists hF (frame_ne _ _ hn) hA
  unfold localOrder
  rw [order_first hF (frame_ne _ _ hn) hA hj]
  exact ⟨Nat.succ_pos _, j.isLt⟩

private theorem top_order (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0)
    (ht : n ≤ localOrder f z) : ∃ a : Coeff, Law.inFrame frames z f = solid n a := by
  have hF := frame_harmonic frames z hf
  obtain ⟨A, hA⟩ := represents_of_zero hF (by rwa [frame_value])
  obtain ⟨j, hj⟩ := first_exists hF (frame_ne _ _ hn) hA
  unfold localOrder at ht
  rw [order_first hF (frame_ne _ _ hn) hA hj] at ht
  have hjn : j.val + 1 = n := Nat.le_antisymm j.isLt ht
  refine ⟨⟨Angular.scale 0 n * (A j).a, Angular.scale 0 n * (A j).b⟩,
    ext_sphere hF.1 (solid_degree _ _) ?_⟩
  intro h hh t
  rw [hA h hh t, solid_eval, Angular.harmonic, wave, sum_eq_single j]
  · simp [Angular.amplitude, radialPart, q, hjn, Angular.base, Angular.raw_zero, mode]; ring
  · intro i _ hne
    have hu : ¬ active (A i) := by
      intro hi
      have := hj.2 _ hi
      exact hne (Fin.ext (by omega))
    rw [inactive hu, mul_zero]
  · simp

theorem sectoral_count (hn : 0 < n) (a b : Coeff) (hab : Angular.det a b ≠ 0) :
    Nat.card (SphereZero (solid n a) (solid n b)) = 2 := by
  have hp (u : Coeff) (i : Bool) : value (solid n u) (liftPoint 0 i) = 0 := by
    rw [lift_value (solid_degree _ _)]
    unfold onChart
    rw [← point_pole 0, solid_eval]
    simp [Angular.radius, zero_pow hn.ne']
  let r (i : Bool) : SphereZero (solid n a) (solid n b) := ⟨liftPoint 0 i, hp a i, hp b i⟩
  have hi : Function.Injective r := fun _ _ he => lift_eq _ (congrArg Subtype.val he)
  have hs : Function.Surjective r := by
    intro w
    obtain ⟨h, hh, t, ht⟩ := covers w.val
    change coords w.val.val = point h t at ht
    obtain ⟨ha, hb⟩ := w.property
    change eval (coords w.val.val) _ = 0 at ha hb
    rw [ht, solid_eval] at ha hb
    have hz : Angular.radius h = 0 := by
      by_contra h0
      have hu := (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ h0)
      have hv := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ h0)
      unfold mode at hu hv
      have hc : Real.cos (n * t) = 0 := by
        apply (mul_eq_zero.mp (show Angular.det a b * Real.cos (n * t) = 0 by
          unfold Angular.det; linear_combination b.b * hu - a.b * hv)).resolve_left hab
      have hd : Real.sin (n * t) = 0 := by
        apply (mul_eq_zero.mp (show Angular.det a b * Real.sin (n * t) = 0 by
          unfold Angular.det; linear_combination a.a * hv - b.a * hu)).resolve_left hab
      have := Real.sin_sq_add_cos_sq (n * t)
      simp [hc, hd] at this
    have hh' : h ≠ 0 := by intro he; simp [he, Angular.radius] at hz
    have hne : coords w.val.val 2 ≠ 0 := by rw [ht]; exact hh'
    obtain ⟨i, he⟩ := point_rep w.val hne
    rw [show pointOf w.val = 0 by simp [pointOf, ht, point, hz]] at he
    exact ⟨i, Subtype.ext he⟩
  simpa using (Nat.card_congr (Equiv.ofBijective r ⟨hi, hs⟩)).symm

private theorem sectoral_det (hn : 0 < n) (a b : Coeff)
    [Finite (SphereZero (solid n a) (solid n b))] : Angular.det a b ≠ 0 := by
  have hf : Harmonic n (solid n a) := ⟨solid_degree _ _, solid_harmonic _ _⟩
  have hg : Harmonic n (solid n b) := ⟨solid_degree _ _, solid_harmonic _ _⟩
  have hu := (harmonic_coprime hf hg hn).1
  have ha : a.a ≠ 0 ∨ a.b ≠ 0 := by
    by_contra! h
    apply hu
    exact ext_sphere hf.1 (isHomogeneous_zero _ _ _)
      (fun r _ t => by simp [solid_eval, mode, h.1, h.2])
  intro hd
  unfold Angular.det at hd
  have hs : {w | value (solid n a) w = 0 ∧ value (solid n b) w = 0}.Finite :=
    Set.finite_coe_iff.mp inferInstance
  apply hf.infinite_zeros hn
  apply hs.subset
  intro w hw
  refine ⟨hw, ?_⟩
  obtain ⟨h, _, t, ht⟩ := covers w
  change eval (EuclideanSpace.equiv (Fin 3) ℝ w.val) (solid n a) = 0 at hw
  change eval (EuclideanSpace.equiv (Fin 3) ℝ w.val) (solid n b) = 0
  rw [ht, solid_eval, mode] at hw ⊢
  rcases ha with ha|ha
  · apply (mul_eq_zero.mp (show a.a * _ = 0 from ?_)).resolve_left ha
    linear_combination b.a * hw + Angular.radius h ^ n * Real.sin (n * t) * hd
  · apply (mul_eq_zero.mp (show a.b * _ = 0 from ?_)).resolve_left ha
    linear_combination b.b * hw - Angular.radius h ^ n * Real.cos (n * t) * hd

private theorem local_sum (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2 * n ≤ ∑ᶠ z : SphereZero f g, Nat.gcd (localOrder f z.val) (localOrder g z.val) := by
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  have h := sphere_gcd hn hf hg
  refine h.trans (le_of_eq ?_)
  apply finsum_congr
  intro z
  rw [(line_count hf hfn z.property.1).2, (line_count hg hgn z.property.2).2,
      (branches_order hf hfn z.property.1).2, (branches_order hg hgn z.property.2).2]

theorem two_orders (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] (hc : Nat.card (SphereZero f g) = 2)
    (w : SphereZero f g) : n ≤ localOrder f w.val := by
  let : Fintype (SphereZero f g) := Fintype.ofFinite _
  have hs := local_sum hn hf hg
  rw [finsum_eq_sum_of_fintype] at hs
  have hfn := (harmonic_coprime hf hg hn).1
  have hb (z : SphereZero f g) := order_range hf hfn z.property.1
  have he (z : SphereZero f g) :
      Nat.gcd (localOrder f z.val) (localOrder g z.val) ≤ localOrder f z.val :=
    Nat.le_of_dvd (hb z).1 (Nat.gcd_dvd_left _ _)
  by_contra! hlt
  have h' : (∑ z : SphereZero f g, localOrder f z.val) < ∑ _ : SphereZero f g, n :=
    sum_lt_sum (fun z _ => (hb z).2) ⟨w, mem_univ _, hlt⟩
  have hh := (hs.trans (Finset.sum_le_sum (fun z _ => he z))).trans_lt h'
  rw [Nat.card_eq_fintype_card] at hc
  simp [hc] at hh

private def swapSites (f g : Form) : SphereZero f g ≃ SphereZero g f where
  toFun z := ⟨z.val, z.property.symm⟩
  invFun z := ⟨z.val, z.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two distinct zeros characterize the sectoral plane, up to rotation. -/
theorem two_zeros_iff (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g) :
    Nat.card (SphereZero f g) = 2 ↔
      ∃ (p : Sphere) (a b : Coeff), Angular.det a b ≠ 0 ∧
        Law.inFrame frames p f = solid n a ∧ Law.inFrame frames p g = solid n b := by
  constructor
  · intro hc
    let : Finite (SphereZero f g) := Nat.finite_of_card_ne_zero (by omega)
    have hpos : 0 < Nat.card (SphereZero f g) := by omega
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp hpos).1
    have hc' := (Nat.card_congr (swapSites f g)).symm.trans hc
    let : Finite (SphereZero g f) := Finite.of_equiv _ (swapSites f g)
    obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
    obtain ⟨a, ha⟩ := top_order hf hfn w.property.1 (two_orders hn hf hg hc w)
    obtain ⟨b, hb⟩ := top_order hg hgn w.property.2
      (two_orders hn hg hf hc' (swapSites f g w))
    refine ⟨w.val, a, b, ?_, ha, hb⟩
    have he := (Nat.card_congr (rotateZeros frames w.val f g)).trans hc
    rw [ha, hb] at he
    let : Finite (SphereZero (solid n a) (solid n b)) := Nat.finite_of_card_ne_zero (by omega)
    exact sectoral_det hn a b
  · rintro ⟨p, a, b, hab, ha, hb⟩
    rw [← Nat.card_congr (rotateZeros frames p f g), ha, hb]
    exact sectoral_count hn a b hab

/-- The factor 2 and the dependence on n are attained in every degree. -/
theorem sphere_gcd_sharp (hn : 0 < n) :
    ∃ f g, Harmonic n f ∧ Harmonic n g ∧ Nat.card (SphereZero f g) = 2 ∧
      (∑ᶠ z : SphereZero f g,
        Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) = 2 * n := by
  let a : Coeff := ⟨1, 0⟩
  let b : Coeff := ⟨0, 1⟩
  let f := solid n a
  let g := solid n b
  have hf : Harmonic n f := ⟨solid_degree _ _, solid_harmonic _ _⟩
  have hg : Harmonic n g := ⟨solid_degree _ _, solid_harmonic _ _⟩
  have hc : Nat.card (SphereZero f g) = 2 := sectoral_count hn a b (by simp [Angular.det, a, b])
  let : Finite (SphereZero f g) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (SphereZero f g) := Fintype.ofFinite _
  refine ⟨f, g, hf, hg, hc, le_antisymm ?_ (sphere_gcd hn hf hg)⟩
  obtain ⟨hfn, _, _⟩ := harmonic_coprime hf hg hn
  rw [finsum_eq_sum_of_fintype]
  have hs : (∑ _ : SphereZero f g, n) = 2 * n := by
    rw [Nat.card_eq_fintype_card] at hc
    simp [hc]
  refine le_trans (Finset.sum_le_sum ?_) hs.le
  intro z _
  rw [(line_count hf hfn z.property.1).2, (branches_order hf hfn z.property.1).2]
  have ho := order_range hf hfn z.property.1
  exact (Nat.le_of_dvd ho.1 (Nat.gcd_dvd_left _ _)).trans ho.2

end ForgetDB.Harmonics.Signed.Gichev
end
