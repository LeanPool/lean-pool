/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReI

/-! # The end of Part B, XII: the pieces of `Side`

Consequences of the fields of `Side`, and: every piece of depth `j`, and every last piece, is a
`Pce` with the constants `r, R, C`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)

noncomputable section
namespace MLC.Re
open MLC.HC MLC.FinOrb MLC.Rd
open MLC.Btt (Rb)

/-! ## 1. Combinatorics -/

lemma Cmb.Ok.pos {Q : Cmb} {n : ℕ → ℕ} {l b : ℕ} {δ₀ : ℝ} (h : Q.Ok n l b δ₀) (k : ℕ) : 0 < n k :=
  lt_of_lt_of_le (by rw [h.zero]; exact one_pos) (h.mono.monotone (Nat.zero_le k))

lemma Cmb.Ok.fac {Q : Cmb} {n : ℕ → ℕ} {l b : ℕ} {δ₀ : ℝ} (h : Q.Ok n l b δ₀) (k t : ℕ) :
    ∃ q ≤ b ^ t, n (k + t) = n k * q := by
  induction t with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨q, h1, h2⟩ := ih
    obtain ⟨q', h3⟩ := h.dvd (k + t)
    have h4 := h.bdd (k + t)
    rw [h3, mul_comm b] at h4
    have h5 := Nat.le_of_mul_le_mul_left h4 (h.pos (k + t))
    exact
      ⟨q * q', by rw [pow_succ]; exact Nat.mul_le_mul h1 h5, by
        rw [← add_assoc, h3, h2, mul_assoc]⟩

/-- the numbers of the holes -/
lemma enum1 (m q i : ℕ) (_ : 0 < m) :
    ∃ k ≤ q, Nonempty (Fin k ≃ { x : ℕ // x < m * q ∧ x % m = i }) :=
  by
  have hf :
    Function.Injective fun x : { x : ℕ // x < m * q ∧ x % m = i } =>
      (⟨x.val / m, Nat.div_lt_of_lt_mul x.property.1⟩ : Fin q) :=
    fun x y e => by
    have e' : x.val / m = y.val / m := congrArg Fin.val e
    apply Subtype.ext;
    rw [← Nat.div_add_mod x.val m, ← Nat.div_add_mod y.val m, e', x.property.2, y.property.2]
  have := Finite.of_injective _ hf
  refine ⟨Nat.card _, ?_, ⟨(Finite.equivFin _).symm⟩⟩
  simpa using Nat.card_le_card_of_injective _ hf

/-- the numbers of the marks -/
lemma enum2 (m q i : ℕ) (_ : 0 < m) :
    ∃ k ≤ q + 1, Nonempty (Fin k ≃ { x : ℕ // x ∈ Icc 1 (m * q) ∧ x % m = i }) :=
  by
  have hf :
    Function.Injective fun x : { x : ℕ // x ∈ Icc 1 (m * q) ∧ x % m = i } =>
      (⟨x.val / m, Nat.lt_succ_of_le (Nat.div_le_of_le_mul x.property.1.2)⟩ : Fin (q + 1)) :=
    fun x y e => by
    have e' : x.val / m = y.val / m := congrArg Fin.val e
    apply Subtype.ext;
    rw [← Nat.div_add_mod x.val m, ← Nat.div_add_mod y.val m, e', x.property.2, y.property.2]
  have := Finite.of_injective _ hf
  refine ⟨Nat.card _, ?_, ⟨(Finite.equivFin _).symm⟩⟩
  simpa using Nat.card_le_card_of_injective _ hf

lemma mk_facts {m i : ℕ} (hi : i < m) : mk m i ∈ Icc 1 m ∧ mk m i % m = i := by
  unfold mk; split_ifs with h
  · exact ⟨⟨by omega, le_rfl⟩, by rw [Nat.mod_self, h]⟩
  · exact ⟨⟨by omega, hi.le⟩, Nat.mod_eq_of_lt hi⟩

/-! ## 2. Coordinates -/

/-- `Λ χ` -/
def scl (Λ : ℝ) (h : Λ ≠ 0) (χ : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  χ.trans (Homeomorph.mulLeft₀ (Λ : ℂ) (ofReal_ne_zero.2 h))
lemma scl_norm {Λ : ℝ} (h : 0 < Λ) (χ : ℂ ≃ₜ ℂ) (z : ℂ) : ‖scl Λ h.ne' χ z‖ = Λ * ‖χ z‖ := by
  change ‖(Λ : ℂ) * χ z‖ = _
  rw [norm_mul, norm_real, Real.norm_of_nonneg h.le]
lemma scl_symm {Λ : ℝ} (h : Λ ≠ 0) (χ : ℂ ≃ₜ ℂ) (w : ℂ) : (scl Λ h χ).symm w = χ.symm (w / Λ) := by
  change χ.symm ((Λ : ℂ)⁻¹ * w) = _; rw [div_eq_inv_mul]
lemma scl_qc {Λ : ℝ} (h : Λ ≠ 0) {χ : ℂ ≃ₜ ℂ} (hχ : QcH χ) : QcH (scl Λ h χ) :=
  Qc.trans hχ (Str.geometric_mul _)

/-- the coordinate `(z - p) / ρ` -/
def rd (p : ℂ) (ρ : ℝ) (h : ρ ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.addRight (-p)).trans
    (Homeomorph.mulLeft₀ (ρ : ℂ)⁻¹ (inv_ne_zero (ofReal_ne_zero.2 h)))
lemma rd_apply (p : ℂ) {ρ : ℝ} (h : ρ ≠ 0) (z : ℂ) : rd p ρ h z = (ρ : ℂ)⁻¹ * (z - p) := by
  change (ρ : ℂ)⁻¹ * (z + -p) = _; rw [sub_eq_add_neg]
lemma rd_norm (p : ℂ) {ρ : ℝ} (h : 0 < ρ) (z : ℂ) : ‖rd p ρ h.ne' z‖ = ‖z - p‖ / ρ := by
  rw [rd_apply, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg h.le, inv_mul_eq_div]
lemma rd_symm (p : ℂ) {ρ : ℝ} (h : ρ ≠ 0) (w : ℂ) : (rd p ρ h).symm w = p + ρ * w := by
  rw [Homeomorph.symm_apply_eq, rd_apply, add_sub_cancel_left,
    inv_mul_cancel_left₀ (ofReal_ne_zero.2 h)]
lemma rd_qc (p : ℂ) {ρ : ℝ} (h : ρ ≠ 0) : QcH (rd p ρ h) := by
  obtain ⟨K, hK⟩ := Str.geometric_mul (inv_ne_zero (ofReal_ne_zero.2 h))
  exact ⟨K, TnE.geo_trans hK (-p)⟩

lemma _root_.MLC.Re.Bdd.re {ι ι' : Type*} {O : Set ℂ} {a : ℂ} {C : ℝ} {I : Set ι}
    {τ : ι → ℝ → ℂ} (h : Bdd O a C I τ) (f : ι' → ι) (hf : ∀ m, f m ∈ I) :
    Bdd O a C univ fun m => τ (f m) :=
  by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, fun m _ => h3 _ (hf m)⟩

/-! ## 3. The disks of one parameter -/

variable {c : ℂ} {n : ℕ → ℕ} {l b : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ}

/-- the piece of the bush `i` of depth `j` -/
def Om (S : Side c n l Q r Λ R C δ₀) (j i : ℕ) : Set ℂ :=
  {z |
    Λ * ‖S.χ j i z‖ < r ∧
      ∀ i' < n (l * (j + 1)), i' % n (l * j) = i → 1 / r < ‖S.χ (j + 1) i' z‖}
/-- the last piece of the bush `i` of depth `j` -/
def Ol (S : Side c n l Q r Λ R C δ₀) (j i : ℕ) : Set ℂ :=
  {z |
    Λ * ‖S.χ j i z‖ < r ∧
      ∀ κ ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) = i → S.ρ j κ / r < ‖z - pt c κ‖}
/-- outside the bushes of depth `j` -/
def Zz (S : Side c n l Q r Λ R C δ₀) (j : ℕ) : Set ℂ := {z | ∀ i < n (l * j), 1 ≤ Λ * ‖S.χ j i z‖}

variable (S : Side c n l Q r Λ R C δ₀) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)

section
include hr hΛ
lemma ax : 0 < r ∧ 1 < Λ ∧ 0 < 1 / r ∧ 1 / r < 1 :=
  ⟨by linarith, by linarith, one_div_pos.2 (by linarith), by
    rw [div_lt_one (by linarith)]; exact hr⟩

omit S in
lemma lam_le {x : ℝ} (h : Λ * x < r) : x < 1 := by
  by_contra h1
  nlinarith [not_lt.1 h1]

include hQ
omit hr hΛ in
lemma dv1 (j : ℕ) : n (l * j) ∣ n (l * (j + 1)) := by
  obtain ⟨q, -, h⟩ := hQ.fac (l * j) l; exact ⟨q, h⟩

include S
/-- nothing happens at large potential -/
lemma far_out {z : ℂ} (hz : δ₀ ≤ Gr c z) (j : ℕ) : ∀ i < n (l * j), r ≤ ‖S.χ j i z‖ := by
  obtain ⟨r0, L1, -, ir⟩ := ax hr hΛ
  induction j with
  | zero =>
    intro i hi
    have : i = 0 := by rw [mul_zero, hQ.zero] at hi; omega
    subst this
    by_contra h; exact absurd hz (not_le.2 (S.root z (not_le.1 h)))
  | succ j ih =>
    intro i hi
    by_contra h
    have h1 := S.nest j i hi z (not_le.1 h)
    have h2 := ih _ (Nat.mod_lt i (hQ.pos (l * j)))
    nlinarith

lemma zz_mono {j j' : ℕ} (h : j ≤ j') : Zz S j ⊆ Zz S j' := by
  obtain ⟨r0, L1, -, ir⟩ := ax hr hΛ
  induction j', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ k _ ih =>
    refine ih.trans fun z hz i hi => ?_
    by_contra h
    have h1 := S.nest k i hi z ((lam_le hr hΛ ((not_le.1 h).trans hr)).trans hr)
    linarith [hz _ (Nat.mod_lt i (hQ.pos (l * k)))]

/-- the orbit is not in the pieces -/
lemma om_orb {j i : ℕ} (hi : i < n (l * j)) {z : ℂ} (hz : z ∈ Om S j i) : z ∉ Orb c :=
  by
  obtain ⟨r0, L1, -, ir⟩ := ax hr hΛ
  rintro ⟨κ, hκ, rfl⟩
  by_cases h : κ % n (l * j) = i
  · have h1 :=
      hz.2 (κ % n (l * (j + 1))) (Nat.mod_lt _ (hQ.pos _))
        (by rw [Nat.mod_mod_of_dvd _ (dv1 hQ j), h])
    have h2 := S.orb (j + 1) κ hκ
    nlinarith [norm_nonneg (S.χ (j + 1) (κ % n (l * (j + 1))) (pt c κ))]
  · have h1 := S.orb j κ hκ
    have h2 :=
      S.sib j _ (Nat.mod_lt κ (hQ.pos _)) i hi h _
        ((lam_le hr hΛ (h1.trans_lt (ir.trans hr))).trans hr)
    have h3 : Λ * ‖S.χ j i (pt c κ)‖ < r := hz.1
    nlinarith

lemma ol_orb {j i : ℕ} (hi : i < n (l * j)) {z : ℂ} (hz : z ∈ Ol S j i) :
    z ∉ Pts c (n (l * j + 1)) :=
  by
  obtain ⟨r0, L1, -, ir⟩ := ax hr hΛ
  rintro ⟨κ, hκ, rfl⟩
  by_cases h : κ % n (l * j) = i
  · have h1 := hz.2 κ hκ h
    rw [sub_self, norm_zero] at h1
    exact absurd h1 (not_lt.2 (div_nonneg (S.ρ_pos j κ hκ).le r0.le))
  · have h1 := S.orb j κ hκ.1
    have h2 :=
      S.sib j _ (Nat.mod_lt κ (hQ.pos _)) i hi h _
        ((lam_le hr hΛ (h1.trans_lt (ir.trans hr))).trans hr)
    have h3 : Λ * ‖S.χ j i (pt c κ)‖ < r := hz.1
    nlinarith

lemma ring_orb {j i : ℕ} (hi : i < n (l * j)) {z : ℂ} (hz : 1 ≤ Λ * ‖S.χ j i z‖)
    (hz' : ‖S.χ j i z‖ ≤ 1) : z ∉ Orb c :=
  by
  obtain ⟨r0, L1, -, ir⟩ := ax hr hΛ
  rintro ⟨κ, hκ, rfl⟩
  have h1 := S.orb j κ hκ
  by_cases h : κ % n (l * j) = i
  · rw [h] at h1; linarith
  · linarith [S.sib j _ (Nat.mod_lt κ (hQ.pos _)) i hi h _
        ((lam_le hr hΛ (h1.trans_lt (ir.trans hr))).trans hr)]

/-! ## 4. The pieces are `Pce` -/

omit hQ in
theorem pce_mid {j i : ℕ} (hi : i < n (l * j)) {k N : ℕ}
    (e : Fin k ≃ { x : ℕ // x < n (l * (j + 1)) ∧ x % n (l * j) = i })
    (e' : Fin N ≃ { x : ℕ // x ∈ Icc 1 (n (l * (j + 1) + 1)) ∧ x % n (l * j) = i })
    {hm : Fin N → Fin k} (hhm : ∀ m, (e (hm m)).val = (e' m).val % n (l * (j + 1)))
    (hL : Λ ≠ 0) :
    Pce hm r R C (Om S j i) (fun x => pt c (mk (n (l * (j + 1))) (e x)))
      (scl Λ hL (S.χ j i)) (fun x => S.χ (j + 1) (e x)) fun m => S.τ j (e' m) :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have L0 : 0 < Λ := by linarith
  have en : ∀ z, ‖scl Λ hL (S.χ j i) z‖ = Λ * ‖S.χ j i z‖ := scl_norm L0 _
  have all :
    ∀ P : ℕ → Prop, (∀ i' < n (l * (j + 1)), i' % n (l * j) = i → P i') ↔ ∀ x, P (e x) :=
    fun P =>
    ⟨fun h x => h _ (e x).property.1 (e x).property.2, fun h i' h1 h2 => by
      have := h (e.symm ⟨i', h1, h2⟩); rwa [Equiv.apply_symm_apply] at this⟩
  have reg :
    Om S j i = {z | ‖scl Λ hL (S.χ j i) z‖ < r ∧ ∀ x, 1 / r < ‖S.χ (j + 1) (e x) z‖} := by
    ext z; simp only [Om, mem_ofPred_eq, en]; rw [all fun i' => 1 / r < ‖S.χ (j + 1) i' z‖]
  have s1 : (scl Λ hL (S.χ j i)).symm 1 = (S.χ j i).symm (1 / Λ) := scl_symm _ _ _
  refine
    ⟨scl_qc _ (S.qc j i hi), fun x => S.qc _ _ (e x).property.1,
        fun x => S.zero _ _ (e x).property.1, ?_,
      fun x => ?_, fun x y hxy z hz => ?_, fun x z hz => ?_, reg, ?_, fun m => ?_, ?_⟩
  · have :
      DifferentiableOn ℂ (fun z => (Λ : ℂ) * S.χ j i z)
        {z | 1 / r < ‖scl Λ hL (S.χ j i) z‖ ∧ ‖scl Λ hL (S.χ j i) z‖ < r} :=
      ((S.hol j i hi).mono fun z hz =>
            by
            have hz : 1 / r < ‖scl Λ hL (S.χ j i) z‖ ∧ ‖scl Λ hL (S.χ j i) z‖ < r := hz
            rw [en] at hz; exact ⟨hz.1, (lam_le hr hΛ hz.2).trans hr⟩).const_mul
        _
    exact this
  · refine (S.hol (j + 1) _ (e x).property.1).mono fun z hz => ⟨?_, hz.2⟩
    have h1 : 1 / r < ‖S.χ (j + 1) (e x) z‖ := hz.1
    nlinarith
  · exact S.sib _ _ (e x).property.1 _ (e y).property.1 (fun h => hxy (e.injective (Subtype.ext h)))
        z hz
  · rw [en]; have := S.nest j _ (e x).property.1 z hz; rwa [(e x).property.2] at this
  · obtain ⟨x, d, h1, h2, h3, h4, -⟩ := S.size j i hi
    exact
      ⟨x, d, h1, fun z hz => h2 z (by rwa [en] at hz), by simp only [en]; exact h3, fun y =>
        h4 _ (e y).property.1 (e y).property.2⟩
  · have := S.τ_pth j _ (e' m).property.1
    rw [(e' m).property.2] at this
    rw [s1]; simp only [hhm]; exact this
  · rw [s1]; exact (S.τ_bdd j i hi).re (fun m => (e' m).val) fun m => (e' m).property

omit hQ in
theorem pce_last {j i : ℕ} (hi : i < n (l * j)) {k : ℕ}
    (e : Fin k ≃ { x : ℕ // x ∈ Icc 1 (n (l * j + 1)) ∧ x % n (l * j) = i }) (hL : Λ ≠ 0)
    (hρ : ∀ x, S.ρ j (e x) ≠ 0) :
    Pce (fun x : Fin k => x) r R C (Ol S j i) (fun x => pt c (e x)) (scl Λ hL (S.χ j i))
      (fun x => rd (pt c (e x)) (S.ρ j (e x)) (hρ x)) fun m => S.σ j (e m) :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have L0 : 0 < Λ := by linarith
  have en : ∀ z, ‖scl Λ hL (S.χ j i) z‖ = Λ * ‖S.χ j i z‖ := scl_norm L0 _
  have ρ0 : ∀ x, 0 < S.ρ j (e x) := fun x => S.ρ_pos j _ (e x).property.1
  have rn :
    ∀ x z, ‖rd (pt c (e x)) (S.ρ j (e x)) (hρ x) z‖ = ‖z - pt c (e x)‖ / S.ρ j (e x) :=
    fun x z => rd_norm _ (ρ0 x) z
  have all :
    ∀ P : ℕ → Prop, (∀ κ ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) = i → P κ) ↔ ∀ x, P (e x) :=
    fun P =>
    ⟨fun h x => h _ (e x).property.1 (e x).property.2, fun h i' h1 h2 => by
      have := h (e.symm ⟨i', h1, h2⟩); rwa [Equiv.apply_symm_apply] at this⟩
  have reg :
    Ol S j i =
      {z |
        ‖scl Λ hL (S.χ j i) z‖ < r ∧
          ∀ x, 1 / r < ‖rd (pt c (e x)) (S.ρ j (e x)) (hρ x) z‖} :=
    by
    ext z; simp only [Ol, mem_ofPred_eq, en]; rw [all fun κ => S.ρ j κ / r < ‖z - pt c κ‖]
    refine and_congr_right fun _ => forall_congr' fun x => ?_
    rw [rn, div_lt_div_iff₀ r0 (ρ0 x), div_lt_iff₀ r0, one_mul]
  have s1 : (scl Λ hL (S.χ j i)).symm 1 = (S.χ j i).symm (1 / Λ) := scl_symm _ _ _
  refine
    ⟨scl_qc _ (S.qc j i hi), fun x => rd_qc _ _, fun x => by
      rw [rd_apply, sub_self, mul_zero], ?_, fun x => ?_, fun x y hxy z hz => ?_,
      fun x z hz => ?_, reg, ?_, fun m => ?_, ?_⟩
  · have :
      DifferentiableOn ℂ (fun z => (Λ : ℂ) * S.χ j i z)
        {z | 1 / r < ‖scl Λ hL (S.χ j i) z‖ ∧ ‖scl Λ hL (S.χ j i) z‖ < r} :=
      ((S.hol j i hi).mono fun z hz =>
            by
            have hz : 1 / r < ‖scl Λ hL (S.χ j i) z‖ ∧ ‖scl Λ hL (S.χ j i) z‖ < r := hz
            rw [en] at hz; exact ⟨hz.1, (lam_le hr hΛ hz.2).trans hr⟩).const_mul
        _
    exact this
  · have :
      ⇑(rd (pt c (e x)) (S.ρ j (e x)) (hρ x)) = fun z =>
        (S.ρ j (e x) : ℂ)⁻¹ * (z - pt c (e x)) :=
      funext (rd_apply _ _)
    rw [this]; exact Differentiable.differentiableOn (by fun_prop)
  · rw [rn, div_lt_iff₀ (ρ0 x)] at hz
    rw [rn, le_div_iff₀ (ρ0 y)]
    exact
      S.ρ_sib j _ (e x).property.1 _ (e y).property.1 (fun h => hxy (e.injective (Subtype.ext h))) z
          hz
  · rw [rn, div_lt_iff₀ (ρ0 x)] at hz
    rw [en]; have := S.ρ_nest j _ (e x).property.1 z hz; rwa [(e x).property.2] at this
  · obtain ⟨x, d, h1, h2, h3, -, h4⟩ := S.size j i hi
    refine
      ⟨x, d, h1, fun z hz => h2 z (by rwa [en] at hz), by simp only [en]; exact h3, fun y =>
        (h4 _ (e y).property.1 (e y).property.2).trans ?_⟩
    have :
      {z | ‖rd (pt c (e y)) (S.ρ j (e y)) (hρ y) z‖ = 1} =
        sphere (pt c (e y)) (S.ρ j (e y)) :=
      by
      ext z
      rw [mem_ofPred_eq, rn, div_eq_one_iff_eq (ρ0 y).ne', mem_sphere, dist_eq_norm]
    rw [this, diam_sphere_eq _ (ρ0 y).le]; linarith [ρ0 y]
  · have := S.σ_pth j _ (e m).property.1
    rw [(e m).property.2] at this
    rw [s1, rd_symm, mul_one]; exact this
  · rw [s1]; exact (S.σ_bdd j i hi).re (fun m => (e m).val) fun m => (e m).property

end
end MLC.Re
