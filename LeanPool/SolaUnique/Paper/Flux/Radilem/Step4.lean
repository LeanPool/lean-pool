/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Radilem.Step1
public import LeanPool.SolaUnique.Paper.Flux.Radilem.Step3
import LeanPool.SolaUnique.Library.Common.Flux

/-! # Radilem: Step4 -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported

namespace PLaplace.Paper

private theorem average_le_of_subball {n : ℕ} (x₀ : Fin n → ℝ) {r R K : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hK : 0 ≤ K) (f g : (Fin n → ℝ) → ℝ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hf : AEStronglyMeasurable f (volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ))))
    (hg : IntegrableOn g (euclidBall x₀ R : Set (Fin n → ℝ)))
    (hle : ∀ᵐ x ∂volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ)), f x ≤ K * g x) :
    IntegrableOn f (euclidBall x₀ r : Set (Fin n → ℝ)) ∧
      (⨍ x in (euclidBall x₀ r : Set (Fin n → ℝ)), f x) ≤
        (K * (R / r) ^ n) * (⨍ x in (euclidBall x₀ R : Set (Fin n → ℝ)), g x) := by
  let B : Set (Fin n → ℝ) := euclidBall x₀ r
  let D : Set (Fin n → ℝ) := euclidBall x₀ R
  have hBD : B ⊆ D := euclidBall_mono x₀ hrR
  have hR : 0 < R := hr.trans_le hrR
  have hVB : 0 < volume.real B :=
    ENNReal.toReal_pos (volume_euclidBall_ne_zero x₀ hr) (volume_euclidBall_ne_top x₀ r)
  have hVD : 0 < volume.real D :=
    ENNReal.toReal_pos (volume_euclidBall_ne_zero x₀ hR) (volume_euclidBall_ne_top x₀ R)
  have hV : volume.real D = (R / r) ^ n * volume.real B := by
    dsimp [B, D]
    rw [volume_real_euclidBall x₀ hr, volume_real_euclidBall x₀ hR, div_pow]
    field_simp
  have hratio : (volume.real B)⁻¹ = (R / r) ^ n * (volume.real D)⁻¹ := by
    field_simp [hVB.ne', hVD.ne']
    exact hV.trans (mul_comm _ _)
  have hmaj : IntegrableOn (fun x => K * g x) B := (hg.mono_set hBD).const_mul K
  have hfi : IntegrableOn f B := hmaj.mono' hf (hle.mono fun x hx => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₀ x)] using hx)
  have hinter : ∫ x in B, f x ≤ K * ∫ x in D, g x := by
    calc
      _ ≤ ∫ x in B, K * g x := integral_mono_ae hfi hmaj hle
      _ = K * ∫ x in B, g x := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hg (ae_of_all _ hg₀) (ae_of_all _ (fun _ hx => hBD hx))) hK
  refine ⟨hfi, ?_⟩
  simp only [average_eq, measureReal_restrict_apply_univ, smul_eq_mul]
  change (volume.real B)⁻¹ * (∫ x in B, f x) ≤
    K * (R / r) ^ n * ((volume.real D)⁻¹ * ∫ x in D, g x)
  calc
    _ ≤ (volume.real B)⁻¹ * (K * ∫ x in D, g x) :=
      mul_le_mul_of_nonneg_left hinter (inv_nonneg.mpr hVB.le)
    _ = _ := by rw [hratio]; ring

private theorem closed_ball_real_mass_mono {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (m : Radon.LocalSigned Q) (hm₀ : m.neg = 0) (x₀ : Q) {r R : ℝ} (hrR : r ≤ R)
    (hRQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ R} ⊆ (Q : Set (Fin n → ℝ))) :
    m.pos.real (Radon.closedBallIn Q x₀ r) - m.neg.real (Radon.closedBallIn Q x₀ r) ≤
      m.pos.real (Radon.closedBallIn Q x₀ R) - m.neg.real (Radon.closedBallIn Q x₀ R) := by
  let _ := m.pos_lf
  have hc : IsCompact (Radon.closedBallIn Q x₀ R) := by
    unfold Radon.closedBallIn
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact isCompact_euclidClosedBall (x₀ : Fin n → ℝ) R
    · exact fun y hy => ⟨⟨y, hRQ hy⟩, rfl⟩
  simp only [hm₀, measureReal_zero, Pi.zero_apply, sub_zero]
  exact measureReal_mono (fun _ hy => hy.trans hrR) hc.measure_lt_top.ne

private theorem mass_compare_of_record {r R ϰ M m : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : R ^ (-ϰ) * M ≤ r ^ (-ϰ) * m) :
    M ≤ (R / r) ^ ϰ * m := by
  rw [Real.rpow_neg hR.le, Real.rpow_neg hr.le, inv_mul_eq_div, inv_mul_eq_div] at h
  calc
    M ≤ (m / r ^ ϰ) * R ^ ϰ := (div_le_iff₀ (Real.rpow_pos_of_pos hR _)).1 h
    _ = _ := by rw [Real.div_rpow hR.le hr.le]; ring

private theorem mass_of_density_over_radius {n p r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hp : 0 < p - 1) :
    ((m / r ^ (n - p)) ^ (1 / (p - 1)) / r) ^ (p - 1) = m / r ^ (n - 1) := by
  have hbase := div_nonneg hm (Real.rpow_nonneg hr.le (n - p))
  rw [Real.div_rpow (Real.rpow_nonneg hbase _) hr.le, one_div,
    Real.rpow_inv_rpow hbase hp.ne', div_div, ← Real.rpow_add hr]
  congr 2
  ring

/-- `radilem#step4`: the predecessor estimate gives the flux bound
simultaneously for the finite family at all sufficiently small records for each `q`. The
mass bound holds at every record. The full-measure set and the record limits are carried
through from the preceding steps. -/
theorem radilem.step4 (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    let _ : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ (ϰ θ : ℝ) (hϰ : (n : ℝ) - p < ϰ) (hθ : 0 < θ) (hθ' : θ < 1 / 4) (c : ℝ → ℝ),
      (∀ q : ℝ, 1 < q → q < (n : ℝ) / ((n : ℝ) - 1) → 1 ≤ c q) ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      ∀ (I : ℕ) (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
        (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ),
        SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq →
        (∀ i j, (mSeq i j).neg = 0) →
      ∀ m : Radon.LocalSigned Q,
        (∀ (i : Fin I) (φ : C_c(Q, ℝ)),
          Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
            atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))) →
        (∃ N : Set Q, IsPolar p (Subtype.val '' N) ∧ m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) →
      ∀ (v : Fin I → (Fin n → ℝ) → ℝ) (Dv : Fin I → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ i, IsLocalFluxLimit Q p hp hpn (vSeq i) (v i) (Dv i)) →
      ∀ᵐ x₀ : Q ∂(m.pos + m.neg), ∀ (R₀ : ℝ) (hR₀ : 0 < R₀)
        (hadm : {y | len (y - (x₀ : Fin n → ℝ)) ≤ 3 * R₀} ⊆ (Q : Set (Fin n → ℝ))),
        let R : ℕ → ℝ := fun k => θ ^ k * R₀
        let mB : ℝ → ℝ := fun r =>
          m.pos.real (Radon.closedBallIn Q x₀ r) - m.neg.real (Radon.closedBallIn Q x₀ r)
        let records : Set ℕ :=
          {k | IsRecordRadius Q m p hp hpn x₀ R₀ hR₀ hadm ϰ hϰ θ hθ hθ' k}
        (records.Infinite ∧
          Tendsto (fun k : ℕ => (R k) ^ (-ϰ) * mB (R k)) (atTop ⊓ 𝓟 records) atTop) ∧
        (∀ k ∈ records, mB (2 * R k) ≤ θ ^ (-ϰ) * mB (R k)) ∧
        ∀ q : ℝ, 1 < q → q < (n : ℝ) / ((n : ℝ) - 1) →
          ∀ᶠ k in atTop, k ∈ records →
            ∀ i : Fin I,
              IntegrableOn (fun x => len (b x (Dv i x)) ^ q)
                (euclidBall (x₀ : Fin n → ℝ) (2 * R k) : Set (Fin n → ℝ)) ∧
              (⨍ x in (euclidBall (x₀ : Fin n → ℝ) (2 * R k) : Set (Fin n → ℝ)),
                  len (b x (Dv i x)) ^ q) ^ (1 / q) ≤
                c q * mB (R k) / (R k) ^ ((n : ℝ) - 1) := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp₁ : 0 < p - 1 := by linarith
  obtain ⟨γ, ϰ, θ, hϰ, hθ, hθ', c₃, c₂, -, -, hc₃, hc₂, hstep⟩ :=
    radilem.step3 n p hp hpn ν Λ
  let V : ℝ := (1 / (4 * θ)) ^ n
  let A (q : ℝ) := θ * (c₂ ((p - 1) * q) * (1 + c₃ + θ ^ (-γ)))
  let C (q : ℝ) := Λ * V ^ (1 / q) * A q ^ (p - 1)
  let c (q : ℝ) := max 1 (C q)
  refine ⟨ϰ, θ, hϰ, hθ, hθ', c, fun _ _ _ => le_max_left _ _, ?_⟩
  intro Q b hb I hI mSeq vSeq hL hnonneg m hm hpolar v Dv hv
  let i₁ : Fin I := ⟨0, by omega⟩
  obtain ⟨hm₀, u₁, -, -, -, hae⟩ := radilem.step1 p hp hpn ν Λ Q b hb I hI mSeq vSeq
    hL hnonneg m hm hpolar (v i₁) (Dv i₁) (hv i₁)
  filter_upwards [hae] with x₀ hx₀
  intro R₀ hR₀ hadm
  obtain ⟨-, -, hW⟩ := hx₀.2 R₀ hR₀ hadm
  obtain ⟨hinf, hlim, hR, hRQ, hMrec, hi⟩ :=
    hstep Q b hb I hI mSeq vSeq hL hnonneg m hm hm₀ x₀ R₀ hR₀ hadm hW
  let R (k : ℕ) := θ ^ k * R₀
  let mB (r : ℝ) :=
    m.pos.real (Radon.closedBallIn Q x₀ r) - m.neg.real (Radon.closedBallIn Q x₀ r)
  let records : Set ℕ := {k | IsRecordRadius Q m p hp hpn x₀ R₀ hR₀ hadm ϰ hϰ θ hθ hθ' k}
  let M (k : ℕ) := fluxDensity Q p hp hpn m hm₀ x₀ (R k) (hR k) (hRQ k)
  have hmB (r : ℝ) : 0 ≤ mB r := by
    simp only [mB, hm₀, measureReal_zero, Pi.zero_apply, sub_zero, measureReal_nonneg]
  have hM (k : ℕ) : 0 ≤ M k :=
    Real.rpow_nonneg (div_nonneg (hmB _) (Real.rpow_nonneg (hR k).le _)) _
  have hgrid (k : ℕ) (hk : k ∈ records) : R k = θ * R (k - 1) := by
    have hs : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
    conv_lhs => rw [← hs]
    change θ ^ (k - 1 + 1) * R₀ = _
    rw [pow_succ]
    dsimp [R]
    ring
  have hratio (k : ℕ) (hk : k ∈ records) : R (k - 1) / R k = 1 / θ := by
    rw [hgrid k hk, mul_comm θ (R (k - 1)), ← div_div, div_self (hR (k - 1)).ne']
  have hsmall (k : ℕ) (hk : k ∈ records) : 2 * R k ≤ R (k - 1) / 2 := by
    rw [hgrid k hk]
    have h := mul_le_mul_of_nonneg_right hθ'.le (hR (k - 1)).le
    linarith only [h]
  have hmrec (k : ℕ) (hk : k ∈ records) : mB (2 * R k) ≤ θ ^ (-ϰ) * mB (R k) := by
    have hkprev : k - 1 < k := by have := hk.1; omega
    have hden := mass_compare_of_record (hR k) (hR (k - 1)) (hk.2 _ hkprev).le
    rw [hratio k hk, one_div, Real.inv_rpow hθ.le, ← Real.rpow_neg hθ.le] at hden
    have hsr : 2 * R k ≤ R (k - 1) := (hsmall k hk).trans (by linarith [hR (k - 1)])
    exact (closed_ball_real_mass_mono m hm₀ x₀ hsr (hRQ (k - 1))).trans hden
  refine ⟨⟨hinf, hlim⟩, hmrec, ?_⟩
  intro q hq hq'
  have hq₀ : 0 < q := by linarith
  let s := (p - 1) * q
  have hs : 1 ≤ s := by
    have hs' : p - 1 < s := by simpa only [mul_one] using mul_lt_mul_of_pos_left hq hp₁
    linarith only [hp, hs']
  have hs' : s < sStar n p hp hpn := by
    have h := mul_lt_mul_of_pos_right hq' hp₁
    simpa only [s, mul_comm (p - 1) q, div_mul_eq_mul_div, sStar] using h
  have hA : 0 ≤ A q := mul_nonneg hθ.le (mul_nonneg (hc₂ s hs hs').le
    (add_nonneg (by linarith) (Real.rpow_nonneg hθ.le _)))
  have hΛ : 0 ≤ Λ := (zero_le_one.trans hb.2.2.2.1)
  have hV : 0 ≤ V := pow_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hθ.le)) _
  have hC : 0 ≤ Λ * V ^ (1 / q) := mul_nonneg hΛ (Real.rpow_nonneg hV _)
  have per_member (i : Fin I) : ∀ᶠ k in atTop, k ∈ records →
      IntegrableOn (fun x => len (b x (Dv i x)) ^ q)
        (euclidBall (x₀ : Fin n → ℝ) (2 * R k) : Set (Fin n → ℝ)) ∧
      (⨍ x in (euclidBall (x₀ : Fin n → ℝ) (2 * R k) : Set (Fin n → ℝ)),
          len (b x (Dv i x)) ^ q) ^ (1 / q) ≤
        c q * mB (R k) / (R k) ^ ((n : ℝ) - 1) := by
    obtain ⟨hvint, -, hev, hgrad⟩ := hi i (v i) (Dv i) (hv i)
    let Φ (k : ℕ) := fluxExcess Q (v i) x₀ (R k) (hR k) (hRQ k) (hvint k)
    obtain ⟨G, -, hloc, -⟩ := hv i
    filter_upwards [hev] with k habs hk
    let j := k - 1
    let B := euclidBall (x₀ : Fin n → ℝ) (2 * R k)
    let D := euclidBall (x₀ : Fin n → ℝ) (R j / 2)
    let g : (Fin n → ℝ) → ℝ := fun x => len (Dv i x) ^ s
    let F : (Fin n → ℝ) → ℝ := fun x => len (b x (Dv i x)) ^ q
    let E := ⨍ x in (D : Set (Fin n → ℝ)), g x
    have hBcl : closure (B : Set (Fin n → ℝ)) ⊆ {y | len (y - (x₀ : Fin n → ℝ)) ≤ R j} :=
      closure_minimal
        (fun _ hy => (show _ < 2 * R k from hy).le.trans
          ((hsmall k hk).trans (by linarith [hR j])))
        (isClosed_le (continuous_len_sub _) continuous_const)
    have hBcompact : IsCompact (closure (B : Set (Fin n → ℝ))) :=
      (isCompact_euclidClosedBall (x₀ : Fin n → ℝ) (R j)).of_isClosed_subset isClosed_closure hBcl
    have hBclQ := hBcl.trans (hRQ j)
    have hleμ : volume.restrict (B : Set (Fin n → ℝ)) ≤
        volume.restrict (Q : Set (Fin n → ℝ)) :=
      Measure.restrict_mono (subset_closure.trans hBclQ) le_rfl
    have hG := (hloc s hs hs').1.2.1 B hBcompact hBclQ
    have hbG := aestronglyMeasurable_comp_of_caratheodory
      (fun z => (hb.1.1 z).mono_measure hleμ) (ae_mono hleμ hb.1.2) hG.aestronglyMeasurable
    have hFm : AEStronglyMeasurable F (volume.restrict (B : Set (Fin n → ℝ))) :=
      (Real.continuous_rpow_const hq₀.le).comp_aestronglyMeasurable
        (continuous_len.comp_aestronglyMeasurable hbG)
    have hFl : ∀ᵐ x ∂volume.restrict (B : Set (Fin n → ℝ)), F x ≤ Λ ^ q * g x := by
      filter_upwards [ae_mono hleμ hb.2.2.2.2] with x hx
      calc
        F x ≤ (Λ * len (Dv i x) ^ (p - 1)) ^ q :=
          Real.rpow_le_rpow (len_nonneg _) (hx (Dv i x) 0 0).1 hq₀.le
        _ = Λ ^ q * g x := by
          rw [Real.mul_rpow hΛ (Real.rpow_nonneg (len_nonneg _) _), ← Real.rpow_mul (len_nonneg _)]
    obtain ⟨hg, hgb⟩ := hgrad j s hs hs'
    obtain ⟨hFi, hFb⟩ := average_le_of_subball (x₀ : Fin n → ℝ) (by linarith [hR k])
      (hsmall k hk) (Real.rpow_nonneg hΛ q) F g
      (fun _ => Real.rpow_nonneg (len_nonneg _) _) (fun _ => Real.rpow_nonneg (len_nonneg _) _)
      hFm hg hFl
    have hvolratio : (R j / 2) / (2 * R k) = 1 / (4 * θ) := by
      rw [hgrid k hk]
      change (R j / 2) / (2 * (θ * R j)) = _
      field_simp [hθ.ne', (hR j).ne']
      rw [mul_comm (R j) 4, mul_div_assoc, div_self (hR j).ne', mul_one]
      norm_num
    have hMprev : M j ≤ θ ^ (-γ) * M k := by
      have hh := hMrec k hk j (Nat.sub_le _ _)
      change M j ≤ (R j / R k) ^ γ * M k at hh
      rw [hratio k hk, one_div, Real.inv_rpow hθ.le, ← Real.rpow_neg hθ.le] at hh
      exact hh
    have hΦprev : Φ j ≤ (1 + c₃) * M k := habs hk
    have hgb' : R j * E ^ (1 / s) ≤ c₂ s * (1 + c₃ + θ ^ (-γ)) * M k := by
      calc
        _ ≤ c₂ s * (Φ j + M j) := hgb
        _ ≤ c₂ s * ((1 + c₃) * M k + θ ^ (-γ) * M k) :=
          mul_le_mul_of_nonneg_left (add_le_add hΦprev hMprev) (hc₂ s hs hs').le
        _ = _ := by ring
    have hmean : E ^ (1 / s) ≤ A q * (M k / R k) := by
      calc
        _ ≤ (c₂ s * (1 + c₃ + θ ^ (-γ)) * M k) / R j :=
          (le_div_iff₀ (hR j)).2 (by rw [mul_comm (E ^ (1 / s))]; exact hgb')
        _ = _ := by
          dsimp only [A]
          rw [hgrid k hk]
          change _ = θ * (c₂ s * (1 + c₃ + θ ^ (-γ))) * (M k / (θ * R j))
          field_simp
    have hE : 0 ≤ E := average_nonneg fun _ => Real.rpow_nonneg (len_nonneg _) _
    have hpow : E ^ (1 / q) = (E ^ (1 / s)) ^ (p - 1) := by
      rw [← Real.rpow_mul hE, show 1 / s * (p - 1) = 1 / q by dsimp [s]; field_simp]
    have hpower : (M k / R k) ^ (p - 1) = mB (R k) / (R k) ^ ((n : ℝ) - 1) :=
      mass_of_density_over_radius (hR k) (hmB _) hp₁
    have hFb' : (⨍ x in (B : Set (Fin n → ℝ)), F x) ≤ (Λ ^ q * V) * E := by
      change _ ≤ (Λ ^ q * ((R j / 2) / (2 * R k)) ^ n) * E at hFb
      rwa [hvolratio] at hFb
    refine ⟨hFi, ?_⟩
    calc
      _ ≤ ((Λ ^ q * V) * E) ^ (1 / q) :=
        Real.rpow_le_rpow (average_nonneg fun _ => Real.rpow_nonneg (len_nonneg _) _) hFb'
          (one_div_nonneg.mpr hq₀.le)
      _ = (Λ * V ^ (1 / q)) * (E ^ (1 / s)) ^ (p - 1) := by
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hΛ _) hV) hE,
          Real.mul_rpow (Real.rpow_nonneg hΛ _) hV, one_div,
          Real.rpow_rpow_inv hΛ hq₀.ne']
        rw [← one_div, hpow]
      _ ≤ (Λ * V ^ (1 / q)) * (A q * (M k / R k)) ^ (p - 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hE _) hmean hp₁.le) hC
      _ = C q * mB (R k) / (R k) ^ ((n : ℝ) - 1) := by
        rw [Real.mul_rpow hA (div_nonneg (hM k) (hR k).le), hpower]
        dsimp only [C]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (hmB _))
        (Real.rpow_nonneg (hR k).le _)
  filter_upwards [eventually_all.2 per_member] with k hk hrecord i
  exact hk i hrecord

end PLaplace.Paper

end
