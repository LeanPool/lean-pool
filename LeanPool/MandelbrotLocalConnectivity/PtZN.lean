/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbB
public import LeanPool.MandelbrotLocalConnectivity.BuA
public import LeanPool.MandelbrotLocalConnectivity.PbTop

/-! # The comparison map (`Re.Cmp`), I: transfer over the wake

`notes-review/PartB-blueprint.md`, 8.1 and 8.2. An angle is *good* for `(t, t')` if none of its
images under the doubling is between `t` and `t'` (`Gd`). Over the wake of `t, t'` the good rays
exist down to potential `0` (`def_gd`).
* `exists_F0`: **one quasiconformal homeomorphism that maps the points of all good rays, and all
  points of potential `≥ δ₀`, to the points with the same angle and potential.** `δ₀ > 0` is
  arbitrary: the copy without its root is connected (`co_conn`), and there the potential of the
  critical point is `0`.
* `gd_up`, `gd_mono`, `gd_ends`, `gd_inner`: which angles are good. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Pt
open NoWanderingDomains
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.DynR MLC.FinOrb MLC.WakeD MLC.ParamFacts
  MLC.RecordWire MLC.MilS MLC.Pb
open MLC.StarRot hiding St
open MLC.Tun (Po Co)
open MLC.Crossing (rayG cut)
open MLC.Btt (Yb Rb)

variable {n : ℕ} {t t' : ℝ} {r c c₁ c₂ : ℂ}

/-! ## 1. Good angles -/

/-- no image of `θ` under the doubling is between `t` and `t'` -/
def Gd (t t' θ : ℝ) : Prop := ∀ (i : ℕ) (m : ℤ), 0 < i → 2 ^ i * θ + m ∉ Ioo t t'

lemma gd_up {θ : ℝ} (h : Gd t t' θ) (j : ℕ) : Gd t t' (2 ^ j * θ) := fun i m hi => by
  rw [← mul_assoc, ← pow_add]; exact h (i + j) m (by omega)

lemma gd_add {θ : ℝ} (h : Gd t t' θ) (k : ℤ) : Gd t t' (θ + k) := fun i m hi => by
  have := h i (2 ^ i * k + m) hi
  push_cast at this
  rwa [show (2 : ℝ) ^ i * (θ + k) + m = 2 ^ i * θ + (2 ^ i * k + m) by ring]

lemma gd_mono {s s' θ : ℝ} (h : Gd t t' θ) (h1 : t ≤ s) (h2 : s' ≤ t') : Gd s s' θ :=
  fun i m hi h3 => h i m hi ⟨h1.trans_lt h3.1, h3.2.trans_le h2⟩

lemma gd_ends (P : Po n t t' r) : Gd t t' t ∧ Gd t t' t' :=
  ⟨fun i m _ => (Tn.pair P).no i m, fun i m _ => (Tn.pair P).no' i m⟩

lemma gd_inner (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) :
    Gd t t' (t + (t' - t) / 2 ^ n) ∧ Gd t t' (t' - (t' - t) / 2 ^ n) :=
  ⟨fun _ m hi => (off_ang P hc hr hi m).1, fun _ m hi => (off_ang P hc hr hi m).2⟩

/-! ## 2. The transfer -/

/-- **Over the wake the good rays exist down to potential `0`.** -/
theorem def_gd (P : Po n t t' r) {b : ℂ} (hb : b ∈ WP Btt.Phi t t' r) {θ : ℝ}
    (hθ : Gd t t' θ) : Def Yb b θ 0 := by
  have I := itf
  have hT := Tn.wp_sub P hb
  by_cases hM : b ∈ M
  · exact def_conn I.boe (Gr_eq_zero hM) θ
  obtain ⟨τ, g, hg, rfl⟩ := exists_param I.ext hM
  obtain ⟨m, hm⟩ := to_angle I.boe I.ext I.dh I.jan (Tn.pair P) hg hT
  refine (param_def I.ext I.boe I.dh hg).2 fun k m' e => hθ (k + 1) (m - m') k.succ_pos ?_
  rw [e]; push_cast; convert hm using 1; ring

/-- the copy without its root is connected -/
theorem co_conn (P : Po n t t' r) : IsPreconnected (Co n t t' r \ {r}) := by
  obtain ⟨τ, T⟩ := Tn.dht _ _ _ _ P
  have h1 : IsPreconnected (M \ {1 / 4}) := itf.mil_limb McL.landing_per Btt.conn_M.isPreconnected
  have h2 : IsPreconnected (Subtype.val ⁻¹' (M \ {1 / 4}) : Set M) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 sdiff_subset]
  have h3 := h2.image (fun x => ((τ x : M) : ℂ)) (continuous_subtypeVal.comp T.cont).continuousOn
  convert h3 using 1
  ext z
  constructor
  · rintro ⟨hz, hzr⟩
    rw [← T.img] at hz
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hz
    refine ⟨x, ⟨x.property, fun h => hzr ?_⟩, rfl⟩
    have : x = Tun.q4 := Subtype.ext h
    rw [this]; exact T.root
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    refine ⟨by rw [← T.img]; exact ⟨_, ⟨x, rfl⟩, rfl⟩, fun h => hx ?_⟩
    have h4 : x = Tun.q4 := T.inj (Subtype.ext (Eq.trans h T.root.symm))
    rw [h4]; rfl

/-- **The map `F₀`** ([B2, 4.2]) -/
theorem exists_F0 (P : Po n t t' r) (h₁ : c₁ ∈ Co n t t' r) (hr₁ : c₁ ≠ r)
    (h₂ : c₂ ∈ Co n t t' r) (hr₂ : c₂ ≠ r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ H : ℂ ≃ₜ ℂ,
      PBw.QcH H ∧ ∀ θ u, 0 < u → (δ₀ ≤ u ∨ Gd t t' θ) → H (Rb c₁ θ u) = Rb c₂ θ u :=
  by
  have I := itf
  set W := WP Btt.Phi t t' r with hW
  have hWo : IsOpen W := Tn.wp_open P
  set δ := δ₀ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < δ₀ := by rw [hδ]; linarith
  have hco : Co n t t' r \ { r } ⊆ W ∩ {b | Gr b 0 < δ} := fun b hb =>
    ⟨co_wp P hb.1 hb.2, by change Gr b 0 < δ; rw [Gr_eq_zero hb.1.1]; exact hδ0⟩
  set W' := connectedComponentIn (W ∩ {b | Gr b 0 < δ}) c₁ with hW'
  have hWδ : IsOpen (W ∩ {b | Gr b 0 < δ}) := hWo.inter (isOpen_lt gr_cont continuous_const)
  have hsub : W' ⊆ W ∩ {b | Gr b 0 < δ} := connectedComponentIn_subset _ _
  have m₁ : c₁ ∈ W' := mem_connectedComponentIn (hco ⟨h₁, hr₁⟩)
  have m₂ : c₂ ∈ W' :=
    (co_conn P).subset_connectedComponentIn ⟨h₁, hr₁⟩ hco
      ⟨h₂, hr₂⟩
        -- the family
  let ι := { p : ℝ × ℝ // p.1 ∈ Ico (0 : ℝ) 1 ∧ 0 < p.2 ∧ (δ₀ ≤ p.2 ∨ Gd t t' p.1) }
  have hdef : ∀ b ∈ W', ∀ i : ι, ∃ s, 0 ≤ s ∧ s < i.val.2 ∧ Def Yb b i.val.1 s := fun b hb i =>
    by
    obtain ⟨⟨θ, u⟩, h1, h2, h3 | h3⟩ := i
    · exact ⟨δ, hδ0.le, hδ1.trans_le h3, Def.above I.boe (hsub hb).2.le⟩
    · exact ⟨0, le_rfl, h2, def_gd P (hsub hb).1 h3⟩
  obtain ⟨H, hH, he⟩ :=
    Pb.transfer (P := fun b (i : ι) => dyr Yb b i.val.1 i.val.2) (W := W')
      hWδ.connectedComponentIn isPreconnected_connectedComponentIn
      (fun i b hb => by
        obtain ⟨s, a1, a2, a3⟩ := hdef b hb i
        exact (dyr_diff I.boe a3 a1 a2).differentiableWithinAt)
      (fun b hb i j e => by
        obtain ⟨s, a1, a2, a3⟩ := hdef b hb i
        obtain ⟨s', b1, b2, b3⟩ := hdef b hb j
        have e1 : i.val.2 = j.val.2 :=
          by
          have h1 := dyr_gr I.boe a3 a1 a2
          rw [show dyr Yb b i.val.1 i.val.2 = dyr Yb b j.val.1 j.val.2 from e,
            dyr_gr I.boe b3 b1 b2] at h1
          exact h1.symm
        obtain ⟨-, m, hm⟩ :=
          dyr_inj I.boe (a3.mono (le_max_left s s')) (b3.mono (le_max_right s s'))
            (a1.trans (le_max_left _ _)) (max_lt a2 (e1 ▸ b2)) (max_lt (e1 ▸ a2) b2) e
        have hi := i.property.1; have hj := j.property.1
        have h1 : (-1 : ℝ) < m := by linarith [hi.2, hj.1]
        have h2 : (m : ℝ) < 1 := by linarith [hi.1, hj.2]
        have h3 : m = 0 :=
          by
          have h1 : (-1 : ℤ) < m := by exact_mod_cast h1
          have h2 : m < (1 : ℤ) := by exact_mod_cast h2
          omega
        rw [h3, Int.cast_zero, add_zero] at hm
        exact Subtype.ext (Prod.ext hm.symm e1))
      m₁ m₂
  have hR : ∀ b ∈ M, ∀ (θ : ℝ) u, 0 < u → dyr Yb b (Int.fract θ) u = Rb b θ u :=
    fun b hb θ u hu => by
    rw [dyr_M I.boe I.eq hb hu, ← (I.dyn hb).add _ ⌊θ⌋ hu, Int.fract_add_floor]
  refine ⟨H, hH, fun θ u hu h => ?_⟩
  have h1 :=
    he
      ⟨(Int.fract θ, u), ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩, hu,
        h.imp id fun h => by
          have := gd_add h (-⌊θ⌋); push_cast at this
          rwa [← sub_eq_add_neg, Int.self_sub_floor] at this⟩
  change H (dyr Yb c₁ (Int.fract θ) u) = dyr Yb c₂ (Int.fract θ) u at h1
  rwa [hR c₁ h₁.1 θ u hu, hR c₂ h₂.1 θ u hu] at h1

end MLC.Pt
