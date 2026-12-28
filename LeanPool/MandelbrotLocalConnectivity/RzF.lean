/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZT
public import LeanPool.MandelbrotLocalConnectivity.ReN
public import LeanPool.MandelbrotLocalConnectivity.RzD

/-! # `Re.Deliver`, VI: the paths `ω`, and the fields `ω_pth`, `step`, `loop`, `tail`, `last`

* `push2`: a path outside `‖χ‖ ≤ 1 / r` is pushed out of `‖χ‖ < 1`;
* `Arms`: **what is left**: the paths `τ`, `σ` with their bounds, arms `e j κ` from the base
  points to the marks, and their relations (`T`, `L`, `P₁`, `P₂`);
* `om`: the paths `ω`, by recursion over the depth, so that `step` holds by definition up to
  `push2`;
* `om_pth`, `om_step`, `om_rr`: `ω j κ` = down the access `κ`, then the arm `e j κ`;
* `om_loop`, `om_last`, `om_tail`: **the fields `loop`, `last`, `tail`**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Pt MLC.Rg MLC.Bus
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.PBw (Lnd cat Pth rad)
open MLC.Prim (fill)
open MLC.Re (rev far rg i0 i1 cat0 cat1 cat_mem cat_mem' catOn Orb Pts pt Bdd)

noncomputable section
namespace MLC.Rz

/-! ## 1. Out of a disk -/

/-- radially out of the disk `‖χ‖ < 1` -/
def po (χ : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ := χ.symm (((max 1 ‖χ z‖⁻¹ : ℝ) : ℂ) * χ z)

theorem push2 {χ : ℂ ≃ₜ ℂ} {r : ℝ} {P : Set ℂ} (hr : 1 < r)
    (h : ∀ z, 1 / r < ‖χ z‖ → ‖χ z‖ ≤ 1 → z ∈ P) {γ : ℝ → ℂ} {a b : ℂ}
    (hγ : Pth ({z | 1 / r < ‖χ z‖} ∩ P) a b γ) (ha : 1 ≤ ‖χ a‖) (hb : 1 ≤ ‖χ b‖) :
    Pth ({z | 1 ≤ ‖χ z‖} ∩ P) a b (po χ ∘ γ) ∧ Lnd P γ (po χ ∘ γ) :=
  by
  have r0 : 0 < 1 / r := by positivity
  set m : ℝ → ℂ → ℝ := fun s z => 1 + s * (max 1 ‖χ z‖⁻¹ - 1) with hm
  set k : ℝ → ℂ → ℂ := fun s z => χ.symm ((m s z : ℂ) * χ z) with hk
  have k1 : ∀ z, k 1 z = po χ z := fun z => by simp only [hk, hm, po]; congr 3; ring
  have k0 : ∀ z, k 0 z = z := fun z => by
    simp only [hk, hm, zero_mul, add_zero, ofReal_one, one_mul, Homeomorph.symm_apply_apply]
  have ko : ∀ s z, 1 ≤ ‖χ z‖ → k s z = z := fun s z hz => by
    simp only [hk, hm]
    rw [max_eq_left (inv_le_one_of_one_le₀ hz), sub_self, mul_zero, add_zero, ofReal_one,
      one_mul, Homeomorph.symm_apply_apply]
      -- inside the disk the norm grows, and stays `≤ 1`
  have kn :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z, 1 / r < ‖χ z‖ → ‖χ z‖ < 1 → ‖χ (k s z)‖ = (1 - s) * ‖χ z‖ + s :=
    fun s hs z h1 h2 => by
    have p : 0 < ‖χ z‖ := r0.trans h1
    have q : 1 ≤ ‖χ z‖⁻¹ := (one_le_inv₀ p).2 h2.le
    have hm0 : 0 ≤ m s z := by simp only [hm]; rw [max_eq_right q]; nlinarith [hs.1]
    simp only [hk, Homeomorph.apply_symm_apply, norm_mul, norm_real,
      Real.norm_of_nonneg hm0]
    simp only [hm]; rw [max_eq_right q]; field_simp; ring
  have kP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ {z | 1 / r < ‖χ z‖} ∩ P, k s z ∈ P :=
    fun s hs z hz => by
    rcases le_or_gt 1 ‖χ z‖ with h1 | h1
    · rw [ko s z h1]; exact hz.2
    · have e := kn s hs z hz.1 h1
      have hz1 : 1 / r < ‖χ z‖ := hz.1
      exact h _ (by rw [e]; nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.2 h1.le)]) (by
            rw [e]
            nlinarith [hs.1, hs.2, mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h1.le)])
  have kc : ContinuousOn (fun q : ℝ × ℝ => k q.1 (γ q.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    by
    have g1 : ContinuousOn (fun q : ℝ × ℝ => χ (γ q.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      χ.continuous.comp_continuousOn (hγ.1.comp continuousOn_snd fun q hq => hq.2)
    have g2 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖χ (γ q.2)‖ ≠ 0 := fun q hq =>
      (r0.trans (hγ.2.1 hq.2).1).ne'
    refine
      χ.symm.continuous.comp_continuousOn
        (ContinuousOn.mul (continuous_ofReal.comp_continuousOn ?_) g1)
    exact
      continuousOn_const.add
        (continuousOn_fst.mul
          ((continuousOn_const.sup (g1.norm.inv₀ g2)).sub continuousOn_const))
  have e0 := hγ.2.2.1; have e1 := hγ.2.2.2
  have hL : Lnd P γ (po χ ∘ γ) :=
    ⟨fun q => k q.1 (γ q.2), kc, fun t _ => ⟨k0 _, k1 _⟩, fun s _ => by
      simp only [e0, e1]
      exact ⟨ko s a ha, ko s b hb⟩, fun s hs t ht =>
      kP s hs _ (hγ.2.1 (Ico_subset_Icc_self ht))⟩
  refine ⟨⟨hL.cont.2, fun t ht => ⟨?_, ?_⟩, ?_, ?_⟩, hL⟩
  · have hz := hγ.2.1 ht
    simp only [mem_ofPred_eq, Function.comp_apply, ← k1]
    rcases le_or_gt 1 ‖χ (γ t)‖ with h1 | h1
    · rwa [ko 1 _ h1]
    · rw [kn 1 i1 _ hz.1 h1]; linarith
  · simp only [Function.comp_apply, ← k1]; exact kP 1 i1 _ (hγ.2.1 ht)
  · rw [Function.comp_apply, e0, ← k1, ko 1 a ha]
  · rw [Function.comp_apply, e1, ← k1, ko 1 b hb]

/-! ## 2. More calculus -/

section paths
variable {P Q : Set ℂ} {a b d e f : ℂ} {α β γ α' β' : ℝ → ℂ}

lemma cat_eq2 (h : EqOn α α' (Icc 0 1)) (h' : EqOn β β' (Icc 0 1)) :
    EqOn (cat α β) (cat α' β') (Icc 0 1) := fun t ht =>
  by
  unfold PBw.cat
  split_ifs with a
  · exact h ⟨by linarith [ht.1], by linarith⟩
  · exact h' ⟨by linarith, by linarith [ht.2]⟩
lemma p_in {V : Set ℂ} (h : Pth (V ∩ P) a b α) : Pth P a b α := pth_mono h inter_subset_right
lemma p_sd {V O : Set ℂ} (h : Pth (V \ O) a b α) : Pth Oᶜ a b α := pth_mono h fun _ hz => hz.2

/-- radially from outside the unit disk of `χ` to the mark -/
lemma circ (χ : ℂ ≃ₜ ℂ) {z : ℂ} (hz : 1 ≤ ‖χ z‖) :
    ∃ ω, Pth {z | 1 ≤ ‖χ z‖} z (χ.symm 1) ω :=
  by
  have hne : χ z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz)
  obtain ⟨w, hw⟩ : ∃ w, w = Complex.log (χ z) := ⟨_, rfl⟩
  have hre : 0 ≤ w.re := by rw [hw, log_re]; exact Real.log_nonneg hz
  have hc : Continuous fun v : ℝ => Complex.exp (((1 - v : ℝ) : ℂ) * w) := by fun_prop
  refine
    ⟨fun v => χ.symm (Complex.exp (((1 - v : ℝ) : ℂ) * w)),
      (χ.symm.continuous.comp hc).continuousOn, fun v hv => ?_, ?_, ?_⟩
  · simp only [mem_ofPred_eq, Homeomorph.apply_symm_apply]
    rw [norm_exp, re_ofReal_mul];
    exact Real.one_le_exp (mul_nonneg (by linarith [hv.2]) hre)
  · simp only [sub_zero, ofReal_one, one_mul, hw, exp_log hne, Homeomorph.symm_apply_apply]
  · simp only [sub_self, ofReal_zero, zero_mul, Complex.exp_zero]

/-- `(g · X) · (g' · X')⁻¹ ≃ g · g'⁻¹` for `X ≃ X'` -/
lemma p_loop {g g' X X' : ℝ → ℂ} {a' : ℂ} (hg : Pth P a b g) (hX : Pth P b d X)
    (hg' : Pth P a' b g') (hX' : Pth P b d X') (h : Lnd P X X') :
    Lnd P (cat (cat g X) (rev (cat g' X'))) (cat g (rev g')) :=
  by
  have r1 := pth_rev hX; have r2 := pth_rev hX'; have r3 := pth_rev hg'
  have e1 : Lnd P (rev (cat g' X')) (cat (rev X') (rev g')) :=
    (p_refl (pth_rev (pth_cat hg' hX'))).congr (fun _ _ => rfl) fun t _ =>
      rev_cat (hg'.2.2.2.trans hX'.2.2.1.symm) t
  refine (p_r (pth_cat hg hX) (pth_rev (pth_cat hg' hX')) e1).trans ?_
  refine (p_as hg hX (pth_cat r2 r3)).trans (p_r hg (pth_cat hX (pth_cat r2 r3)) ?_)
  exact (p_l hX (pth_cat r2 r3) h).trans (p_canr hX' r3)

/-- the second half of a path -/
lemma cat_snd (h : ContinuousOn (cat α β) (Icc 0 1)) (e : α 1 = β 0) :
    ContinuousOn β (Icc 0 1) :=
  by
  refine
    (h.comp (f := fun t : ℝ => (1 + t) / 2) (by fun_prop) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
      fun t ht => ?_
  simp only [Function.comp_apply, PBw.cat]
  split_ifs with h1
  · have : t = 0 := by linarith [ht.1]
    subst this; norm_num; exact e.symm
  · congr 1; ring
lemma cat_snd_mem (h : ∀ t ∈ Ico (0 : ℝ) 1, cat α β t ∈ P) (e : α 1 = β 0) :
    ∀ t ∈ Ico (0 : ℝ) 1, β t ∈ P := fun t ht =>
  by
  have h1 := h ((1 + t) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [PBw.cat] at h1
  split_ifs at h1 with h2
  · have : t = 0 := by linarith [ht.1]
    subst this; norm_num at h1; rwa [← e]
  · convert h1 using 2; ring

/--
**the last leg**: `om ≃ r · e` and `e · Z ≃ D · y`, `r · D ≃ G`, so `om · Z ≃ G · y`; the ends of
`Z`, `y` need not be in `Q`
-/
lemma p_last {om r E D G Z y : ℝ → ℂ} (hPQ : P ⊆ Q) (ho : Pth P a d om) (hr : Pth P a b r)
    (hE : Pth P b d E) (hD : Pth P b f D) (hZ : Z 0 = d) (hy : y 0 = f)
    (h1 : Lnd P om (cat r E)) (h2 : Lnd Q (cat E Z) (cat D y)) (h3 : Lnd P (cat r D) G) :
    Lnd Q (cat om Z) (cat G y) :=
  by
  have cz := cat_snd h2.cont.1 (hE.2.2.2.trans hZ.symm);
  have mz := cat_snd_mem h2.mem.1 (hE.2.2.2.trans hZ.symm)
  have cy := cat_snd h2.cont.2 (hD.2.2.2.trans hy.symm);
  have my := cat_snd_mem h2.mem.2 (hD.2.2.2.trans hy.symm)
  have ho' := pth_mono ho hPQ; have hr' := pth_mono hr hPQ; have hE' := pth_mono hE hPQ;
  have hD' := pth_mono hD hPQ
  have hrE := pth_cat hr' hE'; have hrD := pth_cat hr' hD'
  refine
    ((Re.Lnd.mono h1 hPQ).cat (Re.lnd_refl cz mz) (ho.2.2.2.trans hZ.symm)
          (ho'.2.1 i1)).trans
      ?_
  refine
    (Re.assoc hr'.1 hE'.1 cz (hr.2.2.2.trans hE.2.2.1.symm) (hE.2.2.2.trans hZ.symm) hr'.2.1
          hE'.2.1 mz).trans
      ?_
  refine
    ((p_refl hr').cat h2 (hr.2.2.2.trans (cat0.trans hE.2.2.1).symm) (hr'.2.1 i1)).trans ?_
  refine
    (Re.assoc hr'.1 hD'.1 cy (hr.2.2.2.trans hD.2.2.1.symm) (hD.2.2.2.trans hy.symm) hr'.2.1
          hD'.2.1 my).symm.trans
      ?_
  exact (Re.Lnd.mono h3 hPQ).cat (Re.lnd_refl cy my) (hrD.2.2.2.trans hy.symm) (hrD.2.1 i1)

end paths

/-! ## 3. What is left -/

section side
variable {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {Kf : ℕ → Set ℂ}
  {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} {l : ℕ} {s r Λ R δ₀ : ℝ} {φ : ℕ → ℕ → ℂ → ℂ}

/--
**the arms.** `T`: from depth `j` to depth `j + 1`; `L`: two accesses of one bush; `P₁`, `P₂`:
from the mark to the points, through the round hole or along the radius. `fs`: `exists_fst`; `y₁
j` = a path in the sector from the base point to `c`; `ω₁` = the path from far away to the mark of
the bush of depth `0`
-/
structure Arms (y y' : ℕ → ℂ) (t t' : ℕ → ℝ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ) (fs : ℕ → ℕ)
    (S : Side₀ c n l s r Λ R δ₀ φ) (ω₁ : ℝ → ℂ) (C : ℝ) where
  /-- The paths from one depth to the next across the outer rings. -/
  τ : ℕ → ℕ → ℝ → ℂ
  /-- The paths from the mark to the round holes at a fixed depth. -/
  σ : ℕ → ℕ → ℝ → ℂ
  /-- The exterior access paths from the base points to the marked circles. -/
  e : ℕ → ℕ → ℝ → ℂ
  /-- The paths in the characteristic sectors from the base points to the parameter. -/
  y₁ : ℕ → ℝ → ℂ
  τ_pth :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)),
        Pth
          {z |
            Λ * ‖S.χ j (κ % n (l * j)) z‖ < r ∧
              ∀ i < n (l * (j + 1)),
                i % n (l * j) = κ % n (l * j) → 1 / r < ‖S.χ (j + 1) i z‖}
          ((S.χ j (κ % n (l * j))).symm (1 / Λ))
          ((S.χ (j + 1) (κ % n (l * (j + 1)))).symm 1) (τ j κ)
  σ_pth :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        Pth
          {z |
            Λ * ‖S.χ j (κ % n (l * j)) z‖ < r ∧
              ∀ κ' ∈ Icc 1 (n (l * j + 1)),
                κ' % n (l * j) = κ % n (l * j) → S.ρ j κ' / r < ‖z - pt c κ'‖}
          ((S.χ j (κ % n (l * j))).symm (1 / Λ)) (pt c κ + S.ρ j κ) (σ j κ)
  τ_bdd :
    ∀ j,
      ∀ i < n (l * j),
        Bdd
          {z |
            Λ * ‖S.χ j i z‖ < r ∧
              ∀ i' < n (l * (j + 1)), i' % n (l * j) = i → 1 / r < ‖S.χ (j + 1) i' z‖}
          ((S.χ j i).symm (1 / Λ)) C
          {κ | κ ∈ Icc 1 (n (l * (j + 1) + 1)) ∧ κ % n (l * j) = i} (τ j)
  σ_bdd :
    ∀ j,
      ∀ i < n (l * j),
        Bdd
          {z |
            Λ * ‖S.χ j i z‖ < r ∧
              ∀ κ ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) = i → S.ρ j κ / r < ‖z - pt c κ‖}
          ((S.χ j i).symm (1 / Λ)) C {κ | κ ∈ Icc 1 (n (l * j + 1)) ∧ κ % n (l * j) = i}
          (σ j)
  e_pth :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        Pth (Orb c)ᶜ (al c n y (l * j) κ) ((S.χ j (κ % n (l * j))).symm 1) (e j κ)
  e_zero :
    ∀ κ ∈ Icc 1 (n 1),
      e 0 κ =
        cat (rev (rr c n y a δ₀ 0 κ))
          (cat (fun v => far c (sgm (stt a δ₀ 0 κ) (stt a δ₀ 0 1) v)) ω₁)
  y₁_pth :
    ∀ j,
      ContinuousOn (y₁ j) (Icc 0 1) ∧
        y₁ j 0 = y (l * j + 2) ∧
          y₁ j 1 = c ∧
            (∀ v ∈ Icc (0 : ℝ) 1,
                y₁ j v ∈
                  Sec' (Rb c) (n (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1))
                    (t (l * j + 1)) (t' (l * j + 1))) ∧
              ∀ v ∈ Ico (0 : ℝ) 1, y₁ j v ≠ c
  T :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)),
        Lnd (Orb c)ᶜ
          (cat (e j (prs pr (l * j) l κ)) (cat (rg Λ (S.χ j (κ % n (l * j)))) (τ j κ)))
          (cat (DD c n y pr a (l * j) l κ) (e (j + 1) κ))
  L :
    ∀ j N,
      l * j = N + 1 →
        ∀ κ ∈ Icc 1 (n (l * j + 1)),
          ∀ κ' ∈ Icc 1 (n (l * j + 1)),
            κ % n (l * j) = κ' % n (l * j) →
              Lnd (Orb c)ᶜ (cat (dd' c n y pr a N κ) (e j κ))
                (cat (dd' c n y pr a N κ') (e j κ'))
  P₁ :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        Lnd (Pts c (n (l * j + 1)))ᶜ
          (cat (e j κ)
            (cat (rg Λ (S.χ j (κ % n (l * j))))
              (cat (σ j κ) fun v => pt c κ + (1 - v : ℝ) * S.ρ j κ)))
          (cat (dd' c n y pr a (l * j) (κ + n (l * j + 1) * fs (l * j)))
            ((f c)^[κ - 1] ∘ y₁ j))
  P₂ :
    ∀ j,
      ∀ i < n (l * j),
        Lnd ((fun i => pt c (Re.mk (n (l * j)) i)) '' Iio (n (l * j)))ᶜ
          (cat (e j (Re.mk (n (l * j)) i)) (rad (S.χ j i)))
          (cat (dd' c n y pr a (l * j) (Re.mk (n (l * j)) i + n (l * j + 1) * fs (l * j)))
            ((f c)^[Re.mk (n (l * j)) i - 1] ∘ y₁ j))

/-- **the paths `ω`** -/
def om (c : ℂ) (n : ℕ → ℕ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ) (l : ℕ) (δ₀ Λ : ℝ)
    (χ : ℕ → ℕ → ℂ ≃ₜ ℂ) (τ : ℕ → ℕ → ℝ → ℂ) (ω₁ : ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0, κ => cat (fun v => far c (sgm (stt a δ₀ (l * 0) κ) (stt a δ₀ (l * 0) 1) v)) ω₁
  | j + 1, κ =>
    po (χ (j + 1) (κ % n (l * (j + 1)))) ∘
      cat
        (fun v =>
          far c (sgm (stt a δ₀ (l * (j + 1)) κ) (stt a δ₀ (l * j) (prs pr (l * j) l κ)) v))
        (cat (om c n pr a l δ₀ Λ χ τ ω₁ j (prs pr (l * j) l κ))
          (cat (rg Λ (χ j (κ % n (l * j)))) (τ j κ)))

variable (C : ∀ N, 1 ≤ N → Chain c N n t t' ρ y) (L : Lvs c n t t' ρ y y' Kf)
  (A : Acc n t t' pr τ e x a) (S : Side₀ c n l s r Λ R δ₀ φ) (hr : 1 < r) (hΛ : r ≤ Λ)
  (hδ : 0 < δ₀)

include C in
lemma n_dvd (k : ℕ) : n k ∣ n (k + 1) := ((C (k + 1) (by omega)).lt k (by omega)).2
include C in
lemma n_dvd' (k i : ℕ) : n k ∣ n (k + i) := by
  induction i with
  | zero => exact dvd_rfl
  | succ i ih => exact ih.trans (n_dvd C _)
include C in
lemma n_pos (k : ℕ) : 0 < n k := p_pos (C (k + 1) (by omega))
include C in
lemma n_z : n 0 = 1 := (C 1 le_rfl).zero

include C in
lemma mm (j κ : ℕ) : κ % n (l * (j + 1)) % n (l * j) = κ % n (l * j) :=
  Nat.mod_mod_of_dvd _ (show n (l * j) ∣ n (l * (j + 1)) from n_dvd' C (l * j) l)

include S hr hΛ

omit hΛ in
/-- outside the outer curve of one depth is outside the disks of the next depth -/
lemma nest' {j i : ℕ} (hi : i < n (l * (j + 1))) {z : ℂ}
    (h : 1 ≤ Λ * ‖S.χ j (i % n (l * j)) z‖) : r ≤ ‖S.χ (j + 1) i z‖ :=
  by
  by_contra! h1
  have h2 := S.nest j i hi z h1
  have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; exact hr
  linarith

include C in
/-- far out is outside all disks -/
lemma far_out {z : ℂ} (hz : δ₀ ≤ Gr c z) : ∀ j, ∀ i < n (l * j), 1 ≤ ‖S.χ j i z‖ := fun j =>
  by
  induction j with
  | zero =>
    intro i hi
    have h0 : i = 0 := by rw [mul_zero, n_z C] at hi; omega
    subst h0
    by_contra! h1
    have := S.root z (h1.trans hr); linarith
  | succ j ih =>
    intro i hi
    have h1 := ih (i % n (l * j)) (Nat.mod_lt _ (n_pos C _))
    exact
      hr.le.trans
        (nest' S hr hi (h1.trans (le_mul_of_one_le_left (norm_nonneg _) (hr.le.trans hΛ))))

/-- the ring between the curves does not meet the critical orbit -/
lemma ring_off {j i : ℕ} (hi : i < n (l * j)) {z : ℂ} (h1 : 1 / r < Λ * ‖S.χ j i z‖)
    (h2 : ‖S.χ j i z‖ < r) : z ∈ (Orb c)ᶜ :=
  by
  rintro ⟨κ, hκ, rfl⟩
  have h3 := S.orb j κ hκ
  by_cases h : κ % n (l * j) = i
  · rw [h] at h3; linarith
  · have hn : 0 < n (l * j) := by omega
    have h4 :=
      S.sib j _ (Nat.mod_lt κ hn) i hi h (pt c κ)
        (by
          have a1 :
            ‖S.χ j (κ % n (l * j)) (pt c κ)‖ ≤ Λ * ‖S.χ j (κ % n (l * j)) (pt c κ)‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (hr.le.trans hΛ)
          have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; exact hr
          linarith)
    linarith

include C in
/-- the pieces do not meet the critical orbit -/
lemma piece_off {j i : ℕ} (hi : i < n (l * j)) {z : ℂ} (h1 : Λ * ‖S.χ j i z‖ < r)
    (h2 : ∀ i' < n (l * (j + 1)), i' % n (l * j) = i → 1 / r < ‖S.χ (j + 1) i' z‖) :
    z ∈ (Orb c)ᶜ := by
  have hL : 1 ≤ Λ := hr.le.trans hΛ
  have h0 : ‖S.χ j i z‖ < r := (le_mul_of_one_le_left (norm_nonneg _) hL).trans_lt h1
  rcases lt_or_ge (1 / r) (Λ * ‖S.χ j i z‖) with h | h
  · exact ring_off S hr hΛ hi h h0
  rintro ⟨κ, hκ, rfl⟩
  have h3 := S.orb j κ hκ
  have e : κ % n (l * j) = i := by
    by_contra h4
    have :=
      S.sib j _ (Nat.mod_lt κ (n_pos C _)) i hi h4 (pt c κ)
        (by
          have a1 :
            ‖S.χ j (κ % n (l * j)) (pt c κ)‖ ≤ Λ * ‖S.χ j (κ % n (l * j)) (pt c κ)‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hL
          have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; exact hr
          linarith)
    linarith
  have h5 := h2 (κ % n (l * (j + 1))) (Nat.mod_lt _ (n_pos C _)) ((mm C j κ).trans e)
  have h6 := S.orb (j + 1) κ hκ
  have :
    ‖S.χ (j + 1) (κ % n (l * (j + 1))) (pt c κ)‖ ≤
      Λ * ‖S.χ (j + 1) (κ % n (l * (j + 1))) (pt c κ)‖ :=
    le_mul_of_one_le_left (norm_nonneg _) hL
  linarith

include C in
/-- the path `ω₁` exists -/
theorem exists_om {z : ℂ} (hz : 1 ≤ ‖S.χ 0 0 z‖) :
    ∃ ω₁, Pth ({z | 1 ≤ ‖S.χ 0 0 z‖} \ Orb c) z ((S.χ 0 0).symm 1) ω₁ :=
  by
  obtain ⟨ω, h⟩ := circ (S.χ 0 0) hz
  refine ⟨ω, pth_mono h fun u hu => ⟨hu, fun ⟨κ, hκ, e⟩ => ?_⟩⟩
  have h3 := S.orb 0 κ hκ
  rw [mul_zero, n_z C, Nat.mod_one, e] at h3
  have hu1 : 1 ≤ ‖S.χ 0 0 u‖ := hu
  have : ‖S.χ 0 0 u‖ ≤ Λ * ‖S.χ 0 0 u‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (hr.le.trans hΛ)
  have h6 : 1 / r < 1 := (div_lt_one (by linarith)).2 hr
  linarith

variable {ω₁ : ℝ → ℂ} {fs : ℕ → ℕ} {Cst : ℝ} (B : Arms y y' t t' pr a fs S ω₁ Cst)
  (hω :
    Pth ({z | 1 ≤ ‖S.χ 0 0 z‖} \ Orb c) (far c (stt a δ₀ (l * 0) 1)) ((S.χ 0 0).symm 1) ω₁)
include C L A hδ hω

omit C A S hr hΛ hω in
lemma far_gr (N κ : ℕ) : δ₀ ≤ Gr c (far c (stt a δ₀ N κ)) := by
  have h : δ₀ ≤ (stt a δ₀ N κ).2 := pot_le hδ _
  change δ₀ ≤ Gr c (Rb c _ _)
  rw [(L.lv 1 le_rfl).dyn.gr _ _ (hδ.trans_le h)]; exact h

omit C A S hr hΛ hω in
lemma seg_far (N κ N' κ' : ℕ) :
    Pth ({z | δ₀ ≤ Gr c z} ∩ (Orb c)ᶜ) (far c (stt a δ₀ N κ)) (far c (stt a δ₀ N' κ'))
      fun v => far c (sgm (stt a δ₀ N κ) (stt a δ₀ N' κ') v) :=
  by
  have X := (L.lv 1 le_rfl).dyn
  have h1 : ∀ N κ, δ₀ ≤ (stt a δ₀ N κ).2 := fun N κ => pot_le hδ _
  have h2 :=
    hi_pth X.toEx (ray_orb L) (hi_sgm (hδ.trans_le (h1 N κ)) (hδ.trans_le (h1 N' κ'))) sgm0
      sgm1
  refine ⟨h2.1, fun v hv => ⟨?_, h2.2.1 hv⟩, h2.2.2⟩
  have h3 := sgm_ge (h1 N κ) (h1 N' κ') hv
  change δ₀ ≤ Gr c (Rb c _ _)
  rw [X.gr _ _ (hδ.trans_le h3)]; exact h3

include B

omit L A hδ hω in
/-- the ring and the piece from the mark of depth `j` to the mark of depth `j + 1` -/
lemma arm_pth {j κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * (j + 1) + 1))) :
    Pth ({z | 1 / r < ‖S.χ (j + 1) (κ % n (l * (j + 1))) z‖} ∩ (Orb c)ᶜ)
      ((S.χ j (κ % n (l * j))).symm 1) ((S.χ (j + 1) (κ % n (l * (j + 1)))).symm 1)
      (cat (rg Λ (S.χ j (κ % n (l * j)))) (B.τ j κ)) :=
  by
  have hi : κ % n (l * j) < n (l * j) := Nat.mod_lt _ (n_pos C _)
  have hi' : κ % n (l * (j + 1)) < n (l * (j + 1)) := Nat.mod_lt _ (n_pos C _)
  have h1r : 1 / r < 1 := (div_lt_one (by linarith)).2 hr
  obtain ⟨g1, g2, g3, g4⟩ := Re.rg_fac (hr.trans_le hΛ) (S.χ j (κ % n (l * j)))
  refine
    pth_cat (b := (S.χ j (κ % n (l * j))).symm (1 / Λ))
      ⟨g1.continuousOn, fun v hv => ?_, g2, g3⟩
      (pth_mono (B.τ_pth j κ hκ) fun z hz =>
        ⟨hz.2 _ hi' (mm C j κ), piece_off C S hr hΛ hi hz.1 hz.2⟩)
  obtain ⟨b1, b2⟩ := g4 v hv
  refine ⟨?_, ring_off S hr hΛ hi (h1r.trans_le b1) (b2.trans_lt hr)⟩
  have := nest' S hr hi' (z := rg Λ (S.χ j (κ % n (l * j))) v) (by rw [mm C j κ]; exact b1)
  exact (h1r.trans hr).trans_le this

omit hω in
/-- `ω` before it is pushed out -/
lemma raw_pth {j κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * (j + 1) + 1)))
    (ih :
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        Pth ({z | 1 ≤ ‖S.χ j (κ % n (l * j)) z‖} \ Orb c) (far c (stt a δ₀ (l * j) κ))
          ((S.χ j (κ % n (l * j))).symm 1) (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ)) :
    Pth ({z | 1 / r < ‖S.χ (j + 1) (κ % n (l * (j + 1))) z‖} ∩ (Orb c)ᶜ)
      (far c (stt a δ₀ (l * (j + 1)) κ)) ((S.χ (j + 1) (κ % n (l * (j + 1)))).symm 1)
      (cat
        (fun v =>
          far c (sgm (stt a δ₀ (l * (j + 1)) κ) (stt a δ₀ (l * j) (prs pr (l * j) l κ)) v))
        (cat (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j (prs pr (l * j) l κ))
          (cat (rg Λ (S.χ j (κ % n (l * j)))) (B.τ j κ)))) :=
  by
  have h1r : 1 / r < 1 := (div_lt_one (by linarith)).2 hr
  have hi' : κ % n (l * (j + 1)) < n (l * (j + 1)) := Nat.mod_lt _ (n_pos C _)
  obtain ⟨p1, p2⟩ := A.prs_mem (n_dvd C) (l * j) l κ hκ
  have h2 := ih _ p1
  rw [p2] at h2
  refine
    pth_cat
      (pth_mono (seg_far L hδ _ _ _ _) fun z hz =>
        ⟨h1r.trans_le (far_out C S hr hΛ hz.1 (j + 1) _ hi'), hz.2⟩)
      (pth_cat (pth_mono h2 fun z hz => ⟨?_, hz.2⟩) (arm_pth C S hr hΛ B hκ))
  have hz1 : 1 ≤ ‖S.χ j (κ % n (l * j)) z‖ := hz.1
  exact
    (h1r.trans hr).trans_le
      (nest' S hr hi'
        (by rw [mm C j κ]; exact hz1.trans (le_mul_of_one_le_left (norm_nonneg _)
            (hr.le.trans hΛ))))

omit hω in
lemma push_om {j κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * (j + 1) + 1)))
    (ih :
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        Pth ({z | 1 ≤ ‖S.χ j (κ % n (l * j)) z‖} \ Orb c) (far c (stt a δ₀ (l * j) κ))
          ((S.χ j (κ % n (l * j))).symm 1) (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ)) :
    Pth ({z | 1 ≤ ‖S.χ (j + 1) (κ % n (l * (j + 1))) z‖} ∩ (Orb c)ᶜ)
        (far c (stt a δ₀ (l * (j + 1)) κ)) ((S.χ (j + 1) (κ % n (l * (j + 1)))).symm 1)
        (om c n pr a l δ₀ Λ S.χ B.τ ω₁ (j + 1) κ) ∧
      Lnd (Orb c)ᶜ
        (cat
          (fun v =>
            far c
              (sgm (stt a δ₀ (l * (j + 1)) κ) (stt a δ₀ (l * j) (prs pr (l * j) l κ)) v))
          (cat (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j (prs pr (l * j) l κ))
            (cat (rg Λ (S.χ j (κ % n (l * j)))) (B.τ j κ))))
        (om c n pr a l δ₀ Λ S.χ B.τ ω₁ (j + 1) κ) :=
  push2 (χ := S.χ (j + 1) (κ % n (l * (j + 1)))) (P := (Orb c)ᶜ) hr
    (fun z h1 h2 =>
      ring_off S hr hΛ (j := j + 1) (Nat.mod_lt _ (n_pos C _))
        (h1.trans_le (le_mul_of_one_le_left (norm_nonneg _) (hr.le.trans hΛ)))
        (h2.trans_lt hr))
    (raw_pth C L A S hr hΛ hδ B hκ ih)
    (far_out C S hr hΛ (far_gr L hδ _ _) (j + 1) _ (Nat.mod_lt _ (n_pos C _))) (by simp)

/-- **`ω_pth`** -/
theorem om_pth (j : ℕ) :
    ∀ κ ∈ Icc 1 (n (l * j + 1)),
      Pth ({z | 1 ≤ ‖S.χ j (κ % n (l * j)) z‖} \ Orb c) (far c (stt a δ₀ (l * j) κ))
        ((S.χ j (κ % n (l * j))).symm 1) (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ) :=
  by
  induction j with
  | zero =>
    intro κ hκ
    have h0 : κ % n (l * 0) = 0 := by rw [mul_zero, n_z C, Nat.mod_one]
    rw [h0]
    exact
      pth_cat
        (pth_mono (seg_far L hδ _ _ _ _) fun z hz =>
          ⟨far_out C S hr hΛ hz.1 0 0 (n_pos C _), hz.2⟩)
        hω
  | succ j ih => exact fun κ hκ => (push_om C L A S hr hΛ hδ B hκ ih).1

/-- **`step`** -/
theorem om_step (j : ℕ) {κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * (j + 1) + 1))) :
    Lnd (Orb c)ᶜ (om c n pr a l δ₀ Λ S.χ B.τ ω₁ (j + 1) κ)
      (cat
        (fun v =>
          far c (sgm (stt a δ₀ (l * (j + 1)) κ) (stt a δ₀ (l * j) (prs pr (l * j) l κ)) v))
        (cat (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j (prs pr (l * j) l κ))
          (cat (rg Λ (S.χ j (κ % n (l * j)))) (B.τ j κ)))) :=
  (push_om C L A S hr hΛ hδ B hκ (om_pth C L A S hr hΛ hδ B hω j)).2.symm

/-- **`ω j κ` = down the access, then the arm** -/
theorem om_rr (j : ℕ) :
    ∀ κ ∈ Icc 1 (n (l * j + 1)),
      Lnd (Orb c)ᶜ (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ)
        (cat (rr c n y a δ₀ (l * j) κ) (B.e j κ)) :=
  by
  induction j with
  | zero =>
    intro κ hκ
    have h1 := om_pth C L A S hr hΛ hδ B hω 0 κ hκ
    have h2 := (p_canr (rr_fac C L A hδ (N := l * 0) hκ) (p_sd h1)).symm
    rw [B.e_zero κ hκ]; exact h2
  | succ j ih =>
    intro κ hκ
    obtain ⟨p1, p2⟩ := A.prs_mem (n_dvd C) (l * j) l κ hκ
    have o1 := p_sd (om_pth C L A S hr hΛ hδ B hω j _ p1)
    have a1 := p_in (arm_pth C S hr hΛ B hκ)
    have g1 := p_in (seg_far (a := a) L hδ (l * (j + 1)) κ (l * j) (prs pr (l * j) l κ))
    have g2 := p_in (seg_far (a := a) L hδ (l * j) (prs pr (l * j) l κ) (l * (j + 1)) κ)
    have g3 := p_in (seg_far (a := a) L hδ (l * (j + 1)) κ (l * (j + 1)) κ)
    rw [p2] at o1
    have e1 := B.e_pth j _ p1
    rw [p2] at e1
    have r1 := rr_fac C L A hδ (N := l * j) p1
    have r2 := rr_fac C L A hδ (N := l * (j + 1)) hκ
    have d1 : Pth (Orb c)ᶜ _ (al c n y (l * (j + 1)) κ) _ := DD_fac C L A (l * j) l κ hκ
    have e2 := B.e_pth (j + 1) κ hκ
    have re := pth_cat r2 e2
    have hp : ∀ N κ, 0 < (stt a δ₀ N κ).2 := fun N κ => hδ.trans_le (pot_le hδ _)
    refine (om_step C L A S hr hΛ hδ B hω j hκ).trans ?_
    have h1 :
      Lnd (Orb c)ᶜ
        (cat (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j (prs pr (l * j) l κ))
          (cat (rg Λ (S.χ j (κ % n (l * j)))) (B.τ j κ)))
        (cat
          (fun v =>
            far c
              (sgm (stt a δ₀ (l * j) (prs pr (l * j) l κ)) (stt a δ₀ (l * (j + 1)) κ) v))
          (cat (rr c n y a δ₀ (l * (j + 1)) κ) (B.e (j + 1) κ))) :=
      ((((p_l o1 a1 (ih _ p1)).trans (p_as r1 e1 a1)).trans
                (p_r r1 (pth_cat e1 a1) (B.T j κ hκ))).trans
            (p_as r1 d1 e2).symm).trans
        ((p_l (pth_cat r1 d1) e2 (rr_DD C L A hδ (n_dvd C) (l * j) l κ hκ)).trans
          (p_as g2 r2 e2))
    refine
      (p_r g1 (pth_cat o1 a1) h1).trans
        ((p_as g1 g2 re).symm.trans
          ((p_l (pth_cat g1 g2) re
                (hss (ex L) (ray_orb L) (hp _ _) (hp _ _) (hp _ _))).trans
            ?_))
    refine (const_cat re.1 (ico re.2.1)).congr (cat_eq fun v _ => ?_) (eqOn_refl _ _)
    simp only [re.2.2.1, sgm, sub_self, mul_zero, add_zero]

/-- **`loop`** -/
theorem om_loop (hl : 1 ≤ l) (j : ℕ) {κ κ' : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1)))
    (hκ' : κ' ∈ Icc 1 (n (l * j + 1))) (h : κ % n (l * j) = κ' % n (l * j)) :
    Lnd (Orb c)ᶜ
      (cat (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ) (rev (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ')))
      (ww c n y l δ₀ pr a j κ κ') :=
  by
  have hp : ∀ N κ, 0 < (stt a δ₀ N κ).2 := fun N κ => hδ.trans_le (pot_le hδ _)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hω' := p_sd hω
    have g :
      ∀ N κ N' κ',
        Pth (Orb c)ᶜ (far c (stt a δ₀ N κ)) (far c (stt a δ₀ N' κ')) fun v =>
          far c (sgm (stt a δ₀ N κ) (stt a δ₀ N' κ') v) :=
      fun N κ N' κ' => p_in (seg_far (a := a) L hδ N κ N' κ')
    refine
      (p_loop (g (l * 0) κ (l * 0) 1) hω' (g (l * 0) κ' (l * 0) 1) hω' (p_refl hω')).trans
        ?_
    have h2 :
      Lnd (Orb c)ᶜ (rev fun v => far c (sgm (stt a δ₀ (l * 0) κ') (stt a δ₀ (l * 0) 1) v))
        fun v => far c (sgm (stt a δ₀ (l * 0) 1) (stt a δ₀ (l * 0) κ') v) :=
      (p_refl (pth_rev (g (l * 0) κ' (l * 0) 1))).congr (eqOn_refl _ _) fun v _ => by
        simp only [rev, sgm]; congr 2 <;> ring
    refine (p_r (g (l * 0) κ (l * 0) 1) (pth_rev (g (l * 0) κ' (l * 0) 1)) h2).trans ?_
    exact hss (ex L) (ray_orb L) (hp _ _) (hp _ _) (hp _ _)
  obtain ⟨N, hN⟩ := lj hl hj.ne'
  have hL := B.L j N hN κ hκ κ' hκ' h
  have h0 : n (l * j + 1) = n (N + 2) := by rw [hN]
  have key :
    ∀ κ ∈ Icc 1 (n (l * j + 1)),
      Pth (Orb c)ᶜ (far c (stt a δ₀ (l * j) κ)) (al c n y N (pr N κ))
          (vv c n y l δ₀ pr a j κ) ∧
        Pth (Orb c)ᶜ (al c n y N (pr N κ)) ((S.χ j (κ % n (l * j))).symm 1)
            (cat (dd' c n y pr a N κ) (B.e j κ)) ∧
          Lnd (Orb c)ᶜ (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ)
            (cat (vv c n y l δ₀ pr a j κ) (cat (dd' c n y pr a N κ) (B.e j κ))) :=
    fun κ hκ => by
    have h1 := om_rr C L A S hr hΛ hδ B hω j κ hκ
    have h2 := B.e_pth j κ hκ
    have e1 : l * j - 1 = N := by omega
    simp only [vv, vq, e1]
    generalize om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ = O at h1 ⊢
    generalize B.e j κ = E at h1 h2 ⊢
    rw [hN] at h1 h2 hκ ⊢
    have hq := (A.mem N κ hκ).1
    have d1 := dd_fac C L A (N := N) hκ
    have r1 := rr_fac C L A hδ (N := N) hq
    have r2 := rr_fac C L A hδ (N := N + 1) hκ
    have g1 :=
      hi_pth (ex L) (ray_orb L)
        (hi_sgm (x := stt a δ₀ (N + 1) κ) (y := (a N (pr N κ), δ₀)) (hp _ _) hδ) sgm0 sgm1
    have v1 := pth_cat g1 (dn_pth (ex L) (ray_orb L) (ld_al C L A hq) (al_orb C L A hq) hδ)
    refine ⟨v1, pth_cat d1 h2, h1.trans ?_⟩
    have g2 := p_in (seg_far (a := a) L hδ (N + 1) κ N (pr N κ))
    have g3 := p_in (seg_far (a := a) L hδ N (pr N κ) (N + 1) κ)
    have v2 :=
      hpd (ex L) (ray_orb L) (ld_al C L A hq)
        (hi_sgm (x := stt a δ₀ (N + 1) κ) (y := (a N (pr N κ), δ₀)) (hp _ _) hδ)
        (hi_sgm (x := stt a δ₀ (N + 1) κ) (y := stt a δ₀ N (pr N κ)) (hp _ _) (hp _ _)) hδ
        (hp N (pr N κ)) (sgm0.trans sgm0.symm) sgm1 sgm1
    have w := pth_cat r2 h2
    refine Lnd.symm ?_
    refine (p_as v1 d1 h2).symm.trans (p_l (pth_cat v1 d1) h2 ?_)
    refine
      (p_l v1 d1 v2).trans
        ((p_as g2 r1 d1).trans
          ((p_r g2 (pth_cat r1 d1) (rr_dd C L A hδ (N := N) hκ)).trans
            ((p_as g2 g3 r2).symm.trans
              ((p_l (pth_cat g2 g3) r2
                    (hss (ex L) (ray_orb L) (hp _ _) (hp _ _) (hp _ _))).trans
                ?_))))
    refine (const_cat r2.1 (ico r2.2.1)).congr (cat_eq fun v _ => ?_) (eqOn_refl _ _)
    simp only [r2.2.2.1, sgm, sub_self, mul_zero, add_zero]
  obtain ⟨a1, a2, a3⟩ := key κ hκ
  obtain ⟨b1, b2, b3⟩ := key κ' hκ'
  have o1 := p_sd (om_pth C L A S hr hΛ hδ B hω j κ hκ)
  have o2 := p_sd (om_pth C L A S hr hΛ hδ B hω j κ' hκ')
  have hq : al c n y N (pr N κ') = al c n y N (pr N κ) :=
    by
    rw [h0] at hκ hκ'
    rw [al_pr C A hκ, al_pr C A hκ']
    refine al_eq C ?_
    have := congrArg (· % n N) h
    rw [hN] at this
    simpa only [Nat.mod_mod_of_dvd _ (n_dvd C N)] using this.symm
  rw [hq] at b1 b2; rw [← h] at b2 o2
  have hw :
    ww c n y l δ₀ pr a j κ κ' =
      cat (vv c n y l δ₀ pr a j κ) (rev (vv c n y l δ₀ pr a j κ')) :=
    ite_eq_right hj.ne'
  rw [hw]
  refine ((p_cat o1 (pth_rev o2) a3 (rv b3 (o2.2.1 i1)))).trans (p_loop a1 a2 b1 b2 hL)

/-- the choice of an access along the first ray of each petal (`exists_fst`) -/
def Fst (n : ℕ → ℕ) (t t' : ℕ → ℝ) (pr : ℕ → ℕ → ℕ) (τ e x : ℕ → ℕ → ℝ) (fs : ℕ → ℕ)
    (xs : ℕ → ℝ) : Prop :=
  ∀ N,
    (0 < xs N ∧ xs N < w₁ n N t t') ∧
      ∀ κ ∈ Icc 1 (n (N + 1)),
        κ + n (N + 1) * fs N ∈ Icc 1 (n (N + 2)) ∧
          ptl (n (N + 1)) (κ + n (N + 1) * fs N) = κ ∧
            pr N (κ + n (N + 1) * fs N) = κ ∧
              τ N (κ + n (N + 1) * fs N) = t (N + 1) ∧
                e N (κ + n (N + 1) * fs N) = 1 ∧ x N (κ + n (N + 1) * fs N) = xs N

variable {xs : ℕ → ℝ} (hf : Fst n t t' pr τ e x fs xs)

omit L A S hr hΛ hδ hω B in
/-- the base point `y (N + 2)` and its images -/
lemma al_y (N i k : ℕ) (hk : 1 ≤ k) :
    (f c)^[k - 1] (y (N + 2)) = al c n y (N + 1) (k + n (N + 1) * i) :=
  by
  have h3 := (cu_one (C (N + 2) (by omega))).2
  have h4 := cu_iter (c := c) (n (N + 2)) (y (N + 2)) 1 (k - 1)
  rw [h3, Nat.add_sub_cancel' hk] at h4
  rw [h4]
  exact al_eq C (N := N + 1) (by rw [Nat.add_mul_mod_self_left])

include hf
omit C L S hr hΛ hδ hω B in
lemma a_fst (N : ℕ) {κ : ℕ} (hκ : κ ∈ Icc 1 (n (N + 1))) :
    a (N + 1) (κ + n (N + 1) * fs N) = a N κ + 2 ^ (κ - 1) * xs N :=
  by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := (hf N).2 κ hκ
  rw [A.next N _ h1, h2, h3, h5, h6, one_mul]

omit hω hr hΛ L A S hδ hf B C in
lemma re_c (p q : ℝ) : ((p : ℂ) + (q : ℂ) * I).re = p := by simp
omit hω hr hΛ L A S hδ hf B C in
lemma im_c (p q : ℝ) : ((p : ℂ) + (q : ℂ) * I).im = q := by simp

omit hω hr hΛ in
/--
**far out to the access of the next level, down, and inside the sector to the point: this is `E`**
-/
theorem leg (j : ℕ) {E : ℕ → ℕ → ℝ → ℂ}
    (hE :
      EP c (n (l * j + 1)) (t (l * j + 1)) (t' (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1))
        (a (l * j) 1 + δ₀ * I) (E j 1))
    (hE' : ∀ j κ, E j κ = (f c)^[κ - 1] ∘ E j 1) {κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1))) :
    Lnd (Pts c (n (l * j + 1)))ᶜ
      (cat
        (cat
          (fun v =>
            far c
              (sgm (stt a δ₀ (l * j) κ)
                (stt a δ₀ (l * j + 1) (κ + n (l * j + 1) * fs (l * j))) v))
          (rr c n y a δ₀ (l * j + 1) (κ + n (l * j + 1) * fs (l * j))))
        ((f c)^[κ - 1] ∘ B.y₁ j))
      (E j κ) :=
  by
  obtain ⟨q1, q2, q3, q4, q5⟩ := B.y₁_pth j
  have X := (L.lv 1 le_rfl).dyn
  generalize l * j = N at *
  generalize B.y₁ j = Y at *
  have V := L.lv (N + 1) (by omega)
  have o1 : 1 ∈ Icc 1 (n (N + 1)) := ⟨le_rfl, V.hn⟩
  have hl1 := ((hf N).2 1 o1).1
  have hlκ := ((hf N).2 κ hκ).1
  obtain ⟨x0, x1⟩ := (hf N).1
  have g1 := p_in (seg_far (a := a) L hδ N 1 (N + 1) (1 + n (N + 1) * fs N))
  have r1 := rr_fac C L A hδ (N := N + 1) hl1
  have e0 : (1 : ℕ) - 1 = 0 := rfl
  have ey : al c n y (N + 1) (1 + n (N + 1) * fs N) = Y 0 := by
    rw [q2, ← al_y C N (fs N) 1 le_rfl]; rfl
  have ea := a_fst A hf N o1
  rw [e0, pow_zero, one_mul] at ea
  obtain ⟨z, hz⟩ := A.eq N 1 o1
  rw [e0, pow_zero, one_mul] at hz
  have hpu : (0 : ℝ) < 2 ^ (1 + n (N + 1) * fs N - 1) * δ₀ := by positivity
  have cO : c ∈ Orb c :=
    ⟨1, mem_Ici.2 le_rfl, by simp [Re.pt, f]⟩
      -- the path for `κ = 1`
  have hβ :
    EP c (n (N + 1)) (t (N + 1)) (t' (N + 1)) (y (N + 1)) (y' (N + 1)) (a N 1 + δ₀ * I)
      (cat
        (cat
          (fun v => far c (sgm (stt a δ₀ N 1) (stt a δ₀ (N + 1) (1 + n (N + 1) * fs N)) v))
          (rr c n y a δ₀ (N + 1) (1 + n (N + 1) * fs N)))
        Y) :=
    by
    have gr := pth_cat g1 r1
    have hin :
      ∀ v ∈ Icc (1 / 4 : ℝ) (1 / 2),
        cat
            (fun v =>
              far c (sgm (stt a δ₀ N 1) (stt a δ₀ (N + 1) (1 + n (N + 1) * fs N)) v))
            (rr c n y a δ₀ (N + 1) (1 + n (N + 1) * fs N)) (2 * v) ∈
          Sec' (Rb c) (n (N + 1)) (y (N + 1)) (y' (N + 1)) (t (N + 1)) (t' (N + 1)) :=
      fun v hv =>
      by
      have sec :
        ∀ u,
          0 < u →
            Rb c (a (N + 1) (1 + n (N + 1) * fs N)) u ∈
              Sec' (Rb c) (n (N + 1)) (y (N + 1)) (y' (N + 1)) (t (N + 1)) (t' (N + 1)) :=
        fun u hu =>
        by
        have := V.near (i := 0) x0 (by rw [pow_zero, one_mul]; exact x1) hu
        rw [Sp, Function.iterate_zero, image_id, pow_zero, one_mul] at this
        rwa [ea, hz, show t (N + 1) + z + xs N = t (N + 1) + xs N + z by ring, X.add _ _ hu]
      rcases hv.2.eq_or_lt with h | h
      · rw [h]; norm_num; rw [cat1, r1.2.2.2, ey]; exact q4 0 i0
      · simp only [PBw.cat]
        split_ifs with h1
        · have : v = 1 / 4 := by linarith [hv.1]
          subst this; norm_num; rw [sgm1]; exact sec _ hpu
        · rw [rr, dn, rl_pos (mul_pos (by linarith) hpu)];
          exact sec _ (mul_pos (by linarith) hpu)
    refine
      ⟨catOn gr.1 q1 (gr.2.2.2.trans ey), cat1.trans q3, 1 / 4, fun v =>
        ((a N 1 + 4 * v * xs N : ℝ) : ℂ) +
          ((δ₀ + 4 * v * (2 ^ (1 + n (N + 1) * fs N - 1) * δ₀ - δ₀) : ℝ) : ℂ) * I,
        by norm_num, by norm_num, by fun_prop, by simp, fun v hv => ?_, ?_, fun v hv => ?_,
        fun v hv => ?_⟩
    · have hu : 0 < δ₀ + 4 * v * (2 ^ (1 + n (N + 1) * fs N - 1) * δ₀ - δ₀) :=
        by
        have h1 := pot_le hδ (1 + n (N + 1) * fs N - 1)
        nlinarith [mul_nonneg hv.1 (sub_nonneg.2 h1)]
      refine ⟨by rw [im_c]; exact hu, ?_⟩
      rw [Rc, re_c, im_c]
      simp only [PBw.cat]
      rw [ite_eq_left (by linarith [hv.2]), ite_eq_left (by linarith [hv.2])]
      simp only [far, sgm, stt, ea, e0, pow_zero, one_mul]; congr 1 <;> ring
    · rw [re_c, re_c];
      exact ⟨by linarith, by have : xs N < (t' (N + 1) - t (N + 1)) / 2 ^ n (N + 1) := x1; linarith⟩
    · change (if v ≤ 1 / 2 then _ else _) ∈ _
      split_ifs with h
      · exact hin v ⟨hv.1, h⟩
      · exact q4 _ ⟨by linarith, by linarith [hv.2]⟩
    · change (if v ≤ 1 / 2 then _ else _) ≠ _
      split_ifs with h
      · exact fun h1 =>
          gr.2.1 (show 2 * v ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hv.1], by linarith⟩)
            (by rw [h1]; exact cO)
      · exact
          q5 _
            ⟨by linarith, by linarith [hv.2]⟩
              -- the image under `f^(κ-1)`
  have key :=
    E_uniq L A (l := 1) (j := N) (by simpa only [one_mul] using hE)
      (by simpa only [one_mul] using hβ) (κ := κ) (by simpa only [one_mul] using hκ)
  rw [one_mul] at key
  have hEq : E j κ = (f c)^[κ - 1] ∘ E j 1 := hE' j κ
  rw [hEq]
  refine key.congr ?_ (eqOn_refl _ _)
  rw [Re.map_cat, Re.map_cat]
  obtain ⟨zκ, hzκ⟩ := A.eq N κ hκ
  have eκ := a_fst A hf N hκ
  have pw :
    (2 : ℝ) ^ (κ + n (N + 1) * fs N - 1) = 2 ^ (κ - 1) * 2 ^ (1 + n (N + 1) * fs N - 1) :=
    by rw [← pow_add]; congr 1; have := hκ.1; omega
  have p0 : (0 : ℝ) < 2 ^ (κ - 1) := by
    positivity
      -- one point far out
  have pt1 :
    ∀ v u : ℝ,
      0 < u →
        (f c)^[κ - 1] (Rb c (a N 1 + v * xs N) u) =
          Rb c (a N κ + v * (2 ^ (κ - 1) * xs N)) (2 ^ (κ - 1) * u) :=
    fun v u hu =>
    by
    rw [X.step_iter _ _ _ hu, hz, hzκ, ← X.add _ (zκ - 2 ^ (κ - 1) * z : ℤ) (mul_pos p0 hu)]
    congr 1; push_cast; ring
  refine cat_eq (cat_eq2 (fun v hv => ?_) fun v hv => ?_)
  · simp only [Function.comp_apply, far, sgm, stt, ea, eκ]
    have hu :
      0 < 2 ^ (1 - 1) * δ₀ + v * (2 ^ (1 + n (N + 1) * fs N - 1) * δ₀ - 2 ^ (1 - 1) * δ₀) :=
      by
      rw [e0, pow_zero, one_mul]
      nlinarith [mul_nonneg hv.1 (sub_nonneg.2 (pot_le hδ (1 + n (N + 1) * fs N - 1)))]
    rw [show a N 1 + v * (a N 1 + xs N - a N 1) = a N 1 + v * xs N by ring, pt1 _ _ hu, pw,
      e0]
    congr 1 <;> ring
  · simp only [Function.comp_apply, rr, dn]
    rcases hv.2.eq_or_lt with rfl | h
    · rw [sub_self, zero_mul, zero_mul, rl_zero, rl_zero, ← al_y C N (fs N) 1 le_rfl, ←
        al_y C N (fs N) κ hκ.1];
      rfl
    · have hv' : 0 < 1 - v := by linarith
      rw [rl_pos (mul_pos hv' hpu), rl_pos (mul_pos hv' (by positivity)), ea, eκ,
        show a N 1 + xs N = a N 1 + 1 * xs N by ring, pt1 _ _ (mul_pos hv' hpu), pw]
      congr 1 <;> ring

/-- **`ω`, then to the point = `E`**: the common part of `tail` and `last` -/
theorem om_end (j : ℕ) {E : ℕ → ℕ → ℝ → ℂ}
    (hE :
      EP c (n (l * j + 1)) (t (l * j + 1)) (t' (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1))
        (a (l * j) 1 + δ₀ * I) (E j 1))
    (hE' : ∀ j κ, E j κ = (f c)^[κ - 1] ∘ E j 1) {κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1)))
    {M : Set ℂ} (hM : M ⊆ Pts c (n (l * j + 1))) {Z : ℝ → ℂ}
    (hZ : Z 0 = (S.χ j (κ % n (l * j))).symm 1)
    (h :
      Lnd Mᶜ (cat (B.e j κ) Z)
        (cat (dd' c n y pr a (l * j) (κ + n (l * j + 1) * fs (l * j)))
          ((f c)^[κ - 1] ∘ B.y₁ j))) :
    Lnd Mᶜ (cat (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ) Z) (E j κ) :=
  by
  obtain ⟨h1, -, h3, -, -, -⟩ := (hf (l * j)).2 κ hκ
  have hPO : Pts c (n (l * j + 1)) ⊆ Orb c := image_mono fun _ hk => hk.1
  have d1 := dd_fac C L A h1
  have r1 := rr_dd C L A hδ h1
  rw [h3] at d1 r1
  have hy :
    ((f c)^[κ - 1] ∘ B.y₁ j) 0 = al c n y (l * j + 1) (κ + n (l * j + 1) * fs (l * j)) := by
    rw [Function.comp_apply, (B.y₁_pth j).2.1, al_y C _ (fs (l * j)) κ hκ.1]
  have hl := leg C L A S hδ B hf j hE hE' hκ
  exact
    (p_last (compl_subset_compl.2 (hM.trans hPO))
          (p_sd (om_pth C L A S hr hΛ hδ B hω j κ hκ)) (rr_fac C L A hδ hκ) (B.e_pth j κ hκ)
          d1 hZ hy (om_rr C L A S hr hΛ hδ B hω j κ hκ) h r1).trans
      (Re.Lnd.mono hl (compl_subset_compl.2 hM))

/-- **`last`** -/
theorem om_last (j : ℕ) {E : ℕ → ℕ → ℝ → ℂ}
    (hE :
      EP c (n (l * j + 1)) (t (l * j + 1)) (t' (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1))
        (a (l * j) 1 + δ₀ * I) (E j 1))
    (hE' : ∀ j κ, E j κ = (f c)^[κ - 1] ∘ E j 1) {κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1))) :
    Lnd (Pts c (n (l * j + 1)))ᶜ
      (cat (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j κ)
        (cat (rg Λ (S.χ j (κ % n (l * j))))
          (cat (B.σ j κ) fun v => pt c κ + (1 - v : ℝ) * S.ρ j κ)))
      (E j κ) :=
  om_end C L A S hr hΛ hδ B hω hf j hE hE' hκ Subset.rfl
    (cat0.trans (Re.rg_fac (hr.trans_le hΛ) _).2.1) (B.P₁ j κ hκ)

/-- **`tail`** -/
theorem om_tail (j : ℕ) {E : ℕ → ℕ → ℝ → ℂ}
    (hE :
      EP c (n (l * j + 1)) (t (l * j + 1)) (t' (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1))
        (a (l * j) 1 + δ₀ * I) (E j 1))
    (hE' : ∀ j κ, E j κ = (f c)^[κ - 1] ∘ E j 1) {i : ℕ} (hi : i < n (l * j)) :
    Lnd ((fun i => pt c (Re.mk (n (l * j)) i)) '' Iio (n (l * j)))ᶜ
      (cat (om c n pr a l δ₀ Λ S.χ B.τ ω₁ j (Re.mk (n (l * j)) i)) (rad (S.χ j i)))
      (E j (Re.mk (n (l * j)) i)) :=
  by
  have hle : n (l * j) ≤ n (l * j + 1) := Nat.le_of_dvd (n_pos C _) (n_dvd C _)
  have hm : ∀ i < n (l * j), Re.mk (n (l * j)) i ∈ Icc 1 (n (l * j + 1)) := fun i hi => by
    unfold Re.mk; split_ifs <;> constructor <;> omega
  have hmod : Re.mk (n (l * j)) i % n (l * j) = i :=
    by
    unfold Re.mk; split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt hi
  refine
    om_end C L A S hr hΛ hδ B hω hf j hE hE' (hm i hi) ?_
      (by rw [hmod, PBw.rad, sub_zero]; norm_num) (B.P₂ j i hi)
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨_, hm i hi, rfl⟩

end side
end MLC.Rz
