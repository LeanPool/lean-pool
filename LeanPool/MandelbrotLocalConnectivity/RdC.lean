/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RdA
public import LeanPool.MandelbrotLocalConnectivity.RdB

/-! # The comparison map (package B12), III: maps supported in punctured disks, and their lifts

* `Ed`: a punctured disk around a puncture (or around `∞`), with coordinate; `Lf`: its lift to the
  covering;
* `mover`: the lift of a homotopy that is supported in a punctured disk is known on each lifted
  disk and off the preimage of the disk;
* `Alex`: the isotopy `t S(w/t)`; `Twist`: full turns. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Rd
open MLC.Cusp MLC.ArmLoop

/-- `T` is a lift of `F` -/
structure Lft (B B' : Set ℂ) (p p' F T : ℂ → ℂ) : Prop where
  cont : ContinuousOn T B
  maps : MapsTo T B B'
  eq : ∀ u ∈ B, p' (T u) = F (p u)

lemma Lft.comp {B B' B'' : Set ℂ} {p p' p'' F F' T T' : ℂ → ℂ} (h : Lft B B' p p' F T)
    (h' : Lft B' B'' p' p'' F' T') :
    Lft B B'' p p'' (fun z => F' (F z)) (fun u => T' (T u)) :=
  ⟨h'.cont.comp h.cont h.maps, h'.maps.comp h.maps, fun u hu => by
    rw [h'.eq _ (h.maps hu), h.eq u hu]⟩

/-- a path in the punctured plane has a logarithm -/
lemma log_path {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {ζ : ℂ}
    (hζ : exp ζ = γ t₀) :
    ∃ σ : ℝ → ℂ,
      ContinuousOn σ (Icc 0 1) ∧ σ t₀ = ζ ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (σ t) = γ t :=
  by
  obtain ⟨σ, h1, h2, h3⟩ :=
    (cv_exp 0).lift_path isOpen_compl_singleton hγ h0 ht₀ (mem_univ ζ)
      (by rw [zero_add]; exact hζ)
  exact ⟨σ, h1, h3, fun t ht => by rw [← (h2 t ht).2, zero_add]⟩

/--
`D ⊆ X` is a punctured disk around a puncture of `X`: `co` maps it onto `0 < |w| < r`, with
inverse `e`; a quasiconformal map of the disk that is the identity near the boundary acts on the
plane
-/
structure Ed (X : Set ℂ) (r : ℝ) (D : Set ℂ) (co e : ℂ → ℂ) : Prop where
  op : IsOpen D
  sub : D ⊆ X
  co_c : ContinuousOn co D
  co_ne : ∀ z ∈ D, co z ≠ 0
  co_lt : ∀ z ∈ D, ‖co z‖ < r
  e_c : ContinuousOn e {w | w ≠ 0 ∧ ‖w‖ < r}
  e_m : ∀ w, w ≠ 0 → ‖w‖ < r → e w ∈ D
  co_e : ∀ w, w ≠ 0 → ‖w‖ < r → co (e w) = w
  e_co : ∀ z ∈ D, e (co z) = z
  cl : ∀ r₁ < r, ∃ C, IsClosed C ∧ ∀ z ∈ X, z ∈ C ↔ z ∈ D ∧ ‖co z‖ ≤ r₁
  loc :
    ∀ S : ℂ ≃ₜ ℂ,
      Qc S →
        S 0 = 0 →
          ∀ r₁ < r,
            (∀ w, r₁ ≤ ‖w‖ → S w = w) →
              ∃ G : ℂ ≃ₜ ℂ, Qc G ∧ (∀ z ∈ D, G z = e (S (co z))) ∧ ∀ z ∉ D, G z = z

/-- the half-plane over `0 < |w| < r` -/
def Lh (r : ℝ) : Set ℂ := {ζ | ‖exp ζ‖ < r}

/-- a lifted punctured disk -/
structure Lf (B : Set ℂ) (p : ℂ → ℂ) (r : ℝ) (e E : ℂ → ℂ) : Prop where
  cont : ContinuousOn E (Lh r)
  maps : ∀ ζ ∈ Lh r, E ζ ∈ B
  eq : ∀ ζ ∈ Lh r, p (E ζ) = e (exp ζ)

/--
a family of maps of `0 < |w| < r` that starts at the identity and is the identity for `|w| ≥ r₁`
-/
structure Fam (r r₁ : ℝ) (s : ℝ → ℂ → ℂ) : Prop where
  lt : r₁ < r
  cont : ContinuousOn (fun q : ℝ × ℂ => s q.1 q.2) (Icc 0 1 ×ˢ {0}ᶜ)
  zero : ∀ w, w ≠ 0 → s 0 w = w
  ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, w ≠ 0 → s t w ≠ 0
  small : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, w ≠ 0 → ‖w‖ < r → ‖s t w‖ < r
  out : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, r₁ ≤ ‖w‖ → s t w = w

/-- a homotopy that starts at the identity lifts to the covering -/
theorem lift_htp {B X : Set ℂ} {p : ℂ → ℂ} (h : Cv B X p) (hX : IsOpen X) {A : ℝ → ℂ → ℂ}
    (hA : ContinuousOn (fun q : ℝ × ℂ => A q.1 q.2) (Icc 0 1 ×ˢ X))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ X, A t z ∈ X) (h0 : ∀ z ∈ X, A 0 z = z) :
    ∃ L : ℝ → ℂ → ℂ,
      (∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (L t) B) ∧
        (∀ u ∈ B, ContinuousOn (fun t => L t u) (Icc 0 1)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ B, L t u ∈ B ∧ p (L t u) = A t (p u)) ∧
            ∀ u ∈ B, L 0 u = u :=
  by
  classical
  have hmem : ∀ x : unitInterval × B, (((x.1 : ℝ), p x.2) : ℝ × ℂ) ∈ Icc (0 : ℝ) 1 ×ˢ X :=
    fun x => ⟨x.1.property, h.maps x.2.property⟩
  have hpc : Continuous fun u : B => p u :=
    h.diff.continuousOn.comp_continuous continuous_subtypeVal fun u => u.property
  have hc : Continuous fun x : unitInterval × B => A x.1 (p x.2) :=
    hA.comp_continuous (f := fun x : unitInterval × B => (((x.1 : ℝ), p x.2) : ℝ × ℂ))
      ((continuous_subtypeVal.comp continuous_fst).prodMk (hpc.comp continuous_snd)) hmem
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    h.lift_param hX hc (fun x => hm _ x.1.property _ (h.maps x.2.property)) (f :=
        fun u : B => (u : ℂ))
      continuous_subtypeVal (fun u => u.property) (fun u => (h0 _ (h.maps u.property)).symm)
  let L : ℝ → ℂ → ℂ := fun t u =>
    if hx : t ∈ Icc (0 : ℝ) 1 ∧ u ∈ B then G (⟨t, hx.1⟩, ⟨u, hx.2⟩) else 0
  have hL : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) u (hu : u ∈ B), L t u = G (⟨t, ht⟩, ⟨u, hu⟩) :=
    fun t ht u hu => dite_eq_left ⟨ht, hu⟩
  refine ⟨L, fun t ht => ?_, fun u hu => ?_, fun t ht u hu => ?_, fun u hu => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict (L t) = fun y => G (⟨t, ht⟩, y) := funext fun y => hL t ht y y.property
    rw [this]; exact g1.comp (Continuous.prodMk_right (⟨t, ht⟩ : unitInterval))
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc (0 : ℝ) 1).domRestrict (fun t => L t u) = fun t => G (t, ⟨u, hu⟩) :=
      funext fun t => hL t t.property u hu
    rw [this]; exact g1.comp (Continuous.prodMk_left _)
  · rw [hL t ht u hu]; exact ⟨g2 _, g3 _⟩
  · rw [hL 0 ⟨le_rfl, zero_le_one⟩ u hu]; exact g4 ⟨u, hu⟩

/-- the homotopy of the domain that acts by `s` in the coordinate of the punctured disk -/
theorem Ed.htp {X D : Set ℂ} {co e : ℂ → ℂ} {r r₁ : ℝ} {s : ℝ → ℂ → ℂ} (P : Ed X r D co e)
    (S : Fam r r₁ s) :
    ∃ A : ℝ → ℂ → ℂ,
      (∀ t, ∀ z ∈ D, A t z = e (s t (co z))) ∧
        (∀ t, ∀ z ∉ D, A t z = z) ∧
          ContinuousOn (fun q : ℝ × ℂ => A q.1 q.2) (Icc 0 1 ×ˢ X) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ X, A t z ∈ X) ∧ ∀ z ∈ X, A 0 z = z :=
  by
  classical
  let A : ℝ → ℂ → ℂ := fun t z => if z ∈ D then e (s t (co z)) else z
  have hAD : ∀ t, ∀ z ∈ D, A t z = e (s t (co z)) := fun t z hz => ite_eq_left hz
  have hAn : ∀ t, ∀ z ∉ D, A t z = z := fun t z hz => ite_eq_right hz
  have hsm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ D, s t (co z) ≠ 0 ∧ ‖s t (co z)‖ < r :=
    fun t ht z hz =>
    ⟨S.ne t ht _ (P.co_ne z hz), S.small t ht _ (P.co_ne z hz) (P.co_lt z hz)⟩
  obtain ⟨C, hC, hCD⟩ := P.cl r₁ S.lt
  have hA : ContinuousOn (fun q : ℝ × ℂ => A q.1 q.2) (Icc 0 1 ×ˢ X) :=
    by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    by_cases hzD : z ∈ D
    · have hN : univ ×ˢ D ∈ 𝓝 ((t, z) : ℝ × ℂ) := prod_mem_nhds univ_mem (P.op.mem_nhds hzD)
      have h1 :
        ContinuousWithinAt (fun q : ℝ × ℂ => e (s q.1 (co q.2))) (Icc 0 1 ×ˢ D) (t, z) :=
        by
        refine
          (P.e_c.comp (t := {w | w ≠ 0 ∧ ‖w‖ < r}) (s := Icc (0 : ℝ) 1 ×ˢ D) (f :=
              fun q : ℝ × ℂ => s q.1 (co q.2)) ?_ fun q hq => hsm q.1 hq.1 q.2 hq.2)
            (t, z) ⟨ht, hzD⟩
        exact
          S.cont.comp (s := Icc (0 : ℝ) 1 ×ˢ D) (f := fun q : ℝ × ℂ => (q.1, co q.2))
            (continuousOn_fst.prodMk (P.co_c.comp continuousOn_snd fun q hq => hq.2))
            fun q hq => ⟨hq.1, P.co_ne _ hq.2⟩
      have h2 : ContinuousWithinAt (fun q : ℝ × ℂ => A q.1 q.2) (Icc 0 1 ×ˢ D) (t, z) :=
        h1.congr (fun q hq => hAD _ _ hq.2) (hAD _ _ hzD)
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with q a1 a2 using
        ⟨a1.1, a2.2⟩
    · have hzC : z ∈ Cᶜ := fun h => hzD ((hCD z hz).1 h).1
      have hN : univ ×ˢ Cᶜ ∈ 𝓝 ((t, z) : ℝ × ℂ) :=
        prod_mem_nhds univ_mem (hC.isOpen_compl.mem_nhds hzC)
      refine
        (continuousWithinAt_snd (s := Icc (0 : ℝ) 1 ×ˢ X) (p :=
              (t, z))).congr_of_eventuallyEq
          ?_ (hAn _ _ hzD)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with q a1 a2
      by_cases hq : q.2 ∈ D
      · have h3 : r₁ ≤ ‖co q.2‖ := (not_le.1 fun h => a2.2 ((hCD _ a1.2).2 ⟨hq, h⟩)).le
        rw [hAD _ _ hq, S.out _ a1.1 _ h3, P.e_co _ hq]
      · exact hAn _ _ hq
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ X, A t z ∈ X := fun t ht z hz =>
    by
    by_cases hzD : z ∈ D
    · rw [hAD _ _ hzD]; exact P.sub (P.e_m _ (hsm t ht z hzD).1 (hsm t ht z hzD).2)
    · rw [hAn _ _ hzD]; exact hz
  have h0 : ∀ z ∈ X, A 0 z = z := fun z hz =>
    by
    by_cases hzD : z ∈ D
    · rw [hAD _ _ hzD, S.zero _ (P.co_ne z hzD), P.e_co z hzD]
    · exact hAn _ _ hzD
  exact ⟨A, hAD, hAn, hA, hm, h0⟩

/-- **the lift of a homotopy that is supported in a punctured disk** -/
theorem mover {B X D : Set ℂ} {p co e : ℂ → ℂ} {r r₁ : ℝ} {s : ℝ → ℂ → ℂ} (h : Cv B X p)
    (hX : IsOpen X) (P : Ed X r D co e) (S : Fam r r₁ s) {G : ℂ → ℂ}
    (hG : ∀ z ∈ D, G z = e (s 1 (co z))) (hG' : ∀ z ∉ D, G z = z) :
    ∃ T, Lft B B p p G T ∧ (∀ u ∈ B, p u ∉ D → T u = u) ∧
      ∀ E, Lf B p r e E → ∀ ζ ∈ Lh r, ∀ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 1) → σ 0 =
          ζ → (∀ t ∈ Icc (0 : ℝ) 1, exp (σ t) = s t (exp ζ)) → T (E ζ) = E (σ 1) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨A, hAD, hAn, hA, hm, h0⟩ := P.htp S
  obtain ⟨L, l1, l2, l3, l4⟩ := lift_htp h hX hA hm h0
  -- a path over `t ↦ A t (p u)` that starts at `u` is `t ↦ L t u`
  have uniq : ∀ u ∈ B, ∀ c : ℝ → ℂ, ContinuousOn c (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, p (c t) =
      A t (p u)) → c 0 = u → L 1 u = c 1 := fun u hu c hc he hc0 =>
    h.uniq (S := Icc (0 : ℝ) 1) isPreconnected_Icc (l2 u hu) hc (fun t ht => (l3 t ht u hu).1)
        (fun t ht => by rw [(l3 t ht u hu).2, he t ht]) i0 (by rw [l4 u hu, hc0]) 1 i1
  refine ⟨L 1, ⟨l1 1 i1, fun u hu => (l3 1 i1 u hu).1, fun u hu => ?_⟩, fun u hu hn => ?_,
      fun E hE ζ hζ σ hσ hσ0 hσe => ?_⟩
  · rw [(l3 1 i1 u hu).2]
    by_cases hzD : p u ∈ D
    · rw [hAD _ _ hzD, hG _ hzD]
    · rw [hAn _ _ hzD, hG' _ hzD]
  · exact uniq u hu (fun _ => u) continuousOn_const (fun t _ => (hAn t _ hn).symm) rfl
  · have hσL : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Lh r := fun t ht => by
      change ‖exp (σ t)‖ < r
      rw [hσe t ht]; exact S.small t ht _ (exp_ne_zero _) hζ
    refine uniq (E ζ) (hE.maps ζ hζ) (fun t => E (σ t)) (hE.cont.comp hσ hσL) (fun t ht => ?_)
        (by simp only [hσ0])
    rw [hE.eq _ (hσL t ht), hσe t ht, hE.eq ζ hζ, hAD _ _ (P.e_m _ (exp_ne_zero _) hζ),
        P.co_e _ (exp_ne_zero _) hζ]

/-! ## The isotopy of Alexander -/

/-- `t S(w/t)`, and `w` for `t = 0` -/
def Alex (S : ℂ → ℂ) (t : ℝ) (w : ℂ) : ℂ := if t = 0 then w else t * S (w / t)

lemma alex_fam {S : ℂ ≃ₜ ℂ} (h0 : S 0 = 0) {r r₁ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r)
    (hS : ∀ w, r₁ ≤ ‖w‖ → S w = w) : Fam r r₁ (Alex S) :=
  by
  have nt : ∀ {t : ℝ} {w : ℂ}, 0 ≤ t → ‖w / (t : ℂ)‖ = ‖w‖ / t := fun ht => by
    rw [norm_div, norm_real, Real.norm_of_nonneg ht]
  have big : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, t * r₁ ≤ ‖w‖ → Alex S t w = w := fun t ht w hw =>
    by
    rcases eq_or_ne t 0 with h1 | h1
    · simp [Alex, h1]
    · have ht0 : 0 < t := lt_of_le_of_ne ht.1 h1.symm
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast h1
      rw [Alex, ite_eq_right h1, hS, mul_div_cancel₀ _ htc]
      rw [nt ht.1, le_div_iff₀ ht0]; linarith
  have inn : ∀ w, ‖w‖ < r₁ → ‖S w‖ < r₁ := fun w hw =>
    by
    by_contra h1
    have h2 := S.injective (hS _ (not_lt.1 h1))
    rw [h2] at h1; exact h1 hw
  refine
    ⟨h, ?_, fun w _ => by simp [Alex], fun t ht w hw => ?_, fun t ht w hw hwr => ?_,
      fun t ht w hw => big t ht w ((mul_le_of_le_one_left hr₁.le ht.2).trans hw)⟩
  · rintro ⟨t, w⟩ ⟨ht, hw⟩
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    rcases eq_or_ne t 0 with h1 | h1
    · subst h1
      refine continuousWithinAt_snd.congr_of_eventuallyEq ?_ (by simp [Alex])
      have h2 : ∀ᶠ q : ℝ × ℂ in 𝓝 (0, w), q.1 * r₁ < ‖q.2‖ :=
        by
        refine (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ?_
        simpa using hw
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with q a1 a2 using
        big _ a1.1 _ (le_of_lt a2)
    · have htc : (t : ℂ) ≠ 0 := by exact_mod_cast h1
      refine ContinuousAt.continuousWithinAt ?_
      have h2 : ContinuousAt (fun q : ℝ × ℂ => (q.1 : ℂ) * S (q.2 / q.1)) (t, w) :=
        by
        have h3 : ContinuousAt (fun q : ℝ × ℂ => (q.1 : ℂ)) (t, w) := by fun_prop
        exact h3.mul (S.continuous.continuousAt.comp (continuousAt_snd.div h3 htc))
      refine h2.congr ?_
      filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds h1] with q hq
      exact (ite_eq_right hq).symm
  · rcases eq_or_ne t 0 with h1 | h1
    · simpa [Alex, h1] using hw
    · have htc : (t : ℂ) ≠ 0 := by exact_mod_cast h1
      rw [Alex, ite_eq_right h1]
      exact mul_ne_zero htc fun h2 => div_ne_zero hw htc (S.injective (h2.trans h0.symm))
  · by_cases h1 : t * r₁ ≤ ‖w‖
    · rw [big t ht w h1]; exact hwr
    · have ht0 : 0 < t :=
        lt_of_le_of_ne ht.1 fun h2 => h1 (by rw [← h2, zero_mul]; exact norm_nonneg _)
      rw [Alex, ite_eq_right ht0.ne', norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      have h3 := inn (w / t) (by rw [nt ht.1, div_lt_iff₀ ht0]; linarith [not_le.1 h1])
      nlinarith [ht.2, norm_nonneg (S (w / t))]

lemma alex_one (S : ℂ → ℂ) (w : ℂ) : Alex S 1 w = S w := by simp [Alex]

/-! ## Full turns -/

/-- the cutoff: `1` for `t ≤ 1`, `0` for `t ≥ r₁` -/
def ctf (r₁ t : ℝ) : ℝ := max 0 (min 1 ((r₁ - t) / (r₁ - 1)))

lemma ctf_low {r₁ t : ℝ} (h : 1 < r₁) (ht : t ≤ 1) : ctf r₁ t = 1 := by
  have : 1 ≤ (r₁ - t) / (r₁ - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [ctf, min_eq_left this, max_eq_right zero_le_one]
lemma ctf_high {r₁ t : ℝ} (h : 1 < r₁) (ht : r₁ ≤ t) : ctf r₁ t = 0 := by
  have : (r₁ - t) / (r₁ - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [ctf, min_eq_right (this.trans zero_le_one), max_eq_left this]
lemma ctf_cont (r₁ : ℝ) : Continuous (ctf r₁) := by unfold ctf; fun_prop
lemma ctf_lip {r₁ : ℝ} (h : 1 < r₁) (s t : ℝ) :
    |ctf r₁ s - ctf r₁ t| ≤ |s - t| / (r₁ - 1) :=
  by
  have h1 :=
    abs_max_sub_max_le_abs (min 1 ((r₁ - s) / (r₁ - 1))) (min 1 ((r₁ - t) / (r₁ - 1))) 0
  have h2 := abs_min_sub_min_le_max (1 : ℝ) ((r₁ - s) / (r₁ - 1)) 1 ((r₁ - t) / (r₁ - 1))
  have h3 : |(r₁ - s) / (r₁ - 1) - (r₁ - t) / (r₁ - 1)| = |s - t| / (r₁ - 1) := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < r₁ - 1),
      show r₁ - s - (r₁ - t) = -(s - t) by ring, abs_neg]
  have h4 : 0 ≤ |s - t| / (r₁ - 1) := div_nonneg (abs_nonneg _) (by linarith)
  rw [sub_self, abs_zero, h3, max_eq_right h4] at h2
  rw [ctf, ctf, max_comm 0, max_comm 0]
  exact h1.trans h2

/-- `w e^{i κ ctf(|w|)}` -/
def tw (r₁ κ : ℝ) (w : ℂ) : ℂ := w * exp ((κ * ctf r₁ ‖w‖ : ℝ) * I)

lemma tw_norm (r₁ κ : ℝ) (w : ℂ) : ‖tw r₁ κ w‖ = ‖w‖ := by
  rw [tw, norm_mul, norm_exp_ofReal_mul_I, mul_one]
lemma tw_tw (r₁ κ : ℝ) (w : ℂ) : tw r₁ (-κ) (tw r₁ κ w) = w := by
  rw [tw, tw_norm, tw, mul_assoc, ← exp_add]
  have : ((κ * ctf r₁ ‖w‖ : ℝ) : ℂ) * I + ((-κ * ctf r₁ ‖w‖ : ℝ) : ℂ) * I = 0 := by push_cast; ring
  rw [this, exp_zero, mul_one]
lemma tw_cont (r₁ κ : ℝ) : Continuous (tw r₁ κ) := by
  have := ctf_cont r₁
  unfold tw; fun_prop

/-- The radial twist as a homeomorphism, with inverse twist of opposite sign. -/
def Tw (r₁ κ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := tw r₁ κ
  invFun := tw r₁ (-κ)
  left_inv := tw_tw r₁ κ
  right_inv w := by simpa using tw_tw r₁ (-κ) w
  continuous_toFun := tw_cont r₁ κ
  continuous_invFun := tw_cont r₁ (-κ)

lemma tw_lip {r₁ : ℝ} (h : 1 < r₁) (κ : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ w v, ‖tw r₁ κ w - tw r₁ κ v‖ ≤ L * ‖w - v‖ :=
  by
  have hd : 0 < r₁ - 1 := by linarith
  refine ⟨1 + r₁ * (|κ| / (r₁ - 1)), by positivity, ?_⟩
  have key :
    ∀ w v : ℂ,
      ‖v‖ ≤ ‖w‖ → ‖tw r₁ κ w - tw r₁ κ v‖ ≤ (1 + r₁ * (|κ| / (r₁ - 1))) * ‖w - v‖ :=
    fun w v hvw =>
    by
    have e1 :
      tw r₁ κ w - tw r₁ κ v =
        (w - v) * exp ((κ * ctf r₁ ‖w‖ : ℝ) * I) +
          v * (exp ((κ * ctf r₁ ‖w‖ : ℝ) * I) - exp ((κ * ctf r₁ ‖v‖ : ℝ) * I)) :=
      by rw [tw, tw]; ring
    have e2 :
      ‖v * (exp ((κ * ctf r₁ ‖w‖ : ℝ) * I) - exp ((κ * ctf r₁ ‖v‖ : ℝ) * I))‖ ≤
        r₁ * (|κ| / (r₁ - 1)) * ‖w - v‖ :=
      by
      rcases le_total r₁ ‖v‖ with h1 | h1
      · rw [ctf_high h h1, ctf_high h (h1.trans hvw), sub_self, mul_zero, norm_zero];
        positivity
      · have e3 :
          exp ((κ * ctf r₁ ‖w‖ : ℝ) * I) - exp ((κ * ctf r₁ ‖v‖ : ℝ) * I) =
            exp ((κ * ctf r₁ ‖v‖ : ℝ) * I) *
              (exp (I * (κ * ctf r₁ ‖w‖ - κ * ctf r₁ ‖v‖ : ℝ)) - 1) :=
          by rw [mul_sub, mul_one, ← exp_add]; congr 2; push_cast; ring
        rw [e3, norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul]
        have e4 :
          ‖exp (I * (κ * ctf r₁ ‖w‖ - κ * ctf r₁ ‖v‖ : ℝ)) - 1‖ ≤
            |κ| / (r₁ - 1) * ‖w - v‖ :=
          by
          refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
          rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h5 := abs_norm_sub_norm_le w v
          calc
            _ ≤ |κ| * (|‖w‖ - ‖v‖| / (r₁ - 1)) := by gcongr; exact ctf_lip h _ _
            _ ≤ |κ| * (‖w - v‖ / (r₁ - 1)) := by gcongr
            _ = _ := by ring
        calc
          _ ≤ r₁ * (|κ| / (r₁ - 1) * ‖w - v‖) := by gcongr
          _ = _ := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]; linarith
  intro w v
  rcases le_total ‖v‖ ‖w‖ with h1 | h1
  · exact key w v h1
  · rw [norm_sub_rev, norm_sub_rev w v]; exact key v w h1

lemma tw_fam {r r₁ : ℝ} (h : 1 < r₁) (h' : r₁ < r) (κ : ℝ) :
    Fam r r₁ (fun t => tw r₁ (t * κ)) :=
  by
  have hc := ctf_cont r₁
  refine
    ⟨h', by unfold tw; fun_prop, fun w _ => by simp [tw], fun t _ w hw =>
      mul_ne_zero hw (exp_ne_zero _), fun t _ w _ hw => by rw [tw_norm]; exact hw,
      fun t _ w hw => by simp [tw, ctf_high h hw]⟩

theorem tw_qc {r₁ : ℝ} (h : 1 < r₁) (κ : ℝ) : Qc (Tw r₁ κ) :=
  by
  obtain ⟨L, hL, h1⟩ := tw_lip h κ
  obtain ⟨L', hL', h2⟩ := tw_lip h (-κ)
  obtain ⟨K, hK⟩ := qc_refl
  obtain ⟨S, hS, hq⟩ : ∃ S : ℝ, 0 ≤ S ∧ MLC.BersR.WQ (Homeomorph.refl ℂ) S :=
    by
    obtain ⟨S, h1, h2⟩ := MLC.Mr.wq_of_geometric hK.1
    exact ⟨S, zero_le_one.trans h1, h2 _ hK⟩
  obtain ⟨H, hH⟩ :=
    MLC.Mr.mqc_comp (h := Homeomorph.refl ℂ) (s := tw r₁ κ) (c := L'⁻¹) (C := L)
      (Homeomorph.refl ℂ).continuous (Homeomorph.refl ℂ).injective hS hq
      (isOpen_compl_singleton (x := (0 : ℂ))) (inv_pos.2 hL') fun a _ b _ =>
      ⟨by
        have := h2 (tw r₁ κ a) (tw r₁ κ b)
        rw [tw_tw, tw_tw] at this
        rw [inv_mul_le_iff₀ hL']; exact this, h1 a b⟩
  refine
    MLC.Pb.geo_of (Tw r₁ κ) (E := {0}) (finite_singleton 0) (hh := hH) (z₀ := 0) one_pos
      ⟨fun t => (t + κ : ℝ) * I, by fun_prop, fun t => ?_, by push_cast; ring⟩
  change tw r₁ κ _ - tw r₁ κ 0 = _
  have e : ‖(0 : ℂ) + (1 : ℝ) * exp (t * I)‖ = 1 := by
    rw [zero_add, ofReal_one, one_mul, norm_exp_ofReal_mul_I]
  rw [tw, tw, e, ctf_low h le_rfl, zero_mul, sub_zero, zero_add, ofReal_one, one_mul, ←
    exp_add]
  congr 1; push_cast; ring

end MLC.Rd
