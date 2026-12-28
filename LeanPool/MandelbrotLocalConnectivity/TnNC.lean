/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnNB
public import LeanPool.MandelbrotLocalConnectivity.McLC
public import LeanPool.MandelbrotLocalConnectivity.McLE
public import LeanPool.MandelbrotLocalConnectivity.RayLG
public import LeanPool.MandelbrotLocalConnectivity.BoettR
public import LeanPool.MandelbrotLocalConnectivity.StarRotC
public import LeanPool.MandelbrotLocalConnectivity.SchottkyProof
public import LeanPool.MandelbrotLocalConnectivity.FlowD
public import LeanPool.MandelbrotLocalConnectivity.UzD

/-! # Package N, III: `SepFact` ([McM94, Corollary 6.7])

Paper proof: `notes-review/SepFact-proof.md`, N2.
**`sepFact : ∀ a ∈ M, StarRot.SepFact Btt.Rb a`**, without hypotheses. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.TnN
open MLC.RayL MLC.McL MLC.ArcOrder MLC.StarRot MLC.HypJ MLC.CoverFacts
open MLC.FinOrb (Gr)
open MLC.Prim (fill star)

variable {c v : ℂ} {Φ : ℂ → ℂ}

/-- each preimage of a landing point is a landing point -/
lemma pre_land (hΦ : Boettcher c Φ) {b : ℂ} (hb : ∃ p, Ld (Crossing.rayG Φ) p b) :
    ∀ (n : ℕ) (y : ℂ), (f c)^[n] y = b → ∃ p, Ld (Crossing.rayG Φ) p y
  | 0, y, h => by rw [show y = b from h]; exact hb
  | n + 1, y, h =>
    by
    obtain ⟨p, hp⟩ := pre_land hΦ hb n (f c y) (by rwa [Function.iterate_succ_apply] at h)
    obtain ⟨z, hz, hz'⟩ :=
      ld_pre hΦ (l := 1) (θ := p / 2) (x := f c y)
        (by rwa [pow_one, mul_div_cancel₀ _ two_ne_zero])
    rw [Function.iterate_one] at hz
    rcases f_eq_iff.1 hz with e | e
    · exact ⟨_, e ▸ hz'⟩
    · have := (boe_dyn hΦ).ld_neg hz'
      rw [e, neg_neg] at this; exact ⟨_, this⟩

/-- **a piece contains a landing point** -/
theorem exists_ld (hΦ : Boettcher c Φ) (h0 : Gr c 0 = 0) (hv : v ∈ KJ c)
    (hvi : v ∉ interior (KJ c)) {D : Set ℂ} (hD : Pc (KJ c) v D) (hn : D.Nonempty) :
    ∃ θ y, Ld (Crossing.rayG Φ) θ y ∧ y ∈ D :=
  by
  obtain ⟨b, hfb, hb⟩ := ray_lands hΦ (m := 1) one_pos (θ := 0) ⟨0, by simp⟩
  rw [Function.iterate_one] at hfb
  have hbi := ld_notMem hΦ hb
  have hb0 : b ≠ -b := fun h =>
    by
    have hb' : b = 0 :=
      by
      have : (2 : ℂ) * b = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    refine hbi (CoverFacts.attr_intK (n := 1) one_pos (by simpa using hfb) ?_)
    rw [Function.iterate_one, hb', (deriv_f c 0).deriv]; simp
  obtain ⟨z, hzD, -, hzi⟩ := hD.near (K_conn h0) hv hvi hn one_pos
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hD.op.isOpen_compl z fun h => h.2 hzD
  obtain ⟨n, y, hy, hyb⟩ :=
    McL.dense_pre (Near.schottky Uz.planeUnif) hfb hb0 (hD.sub hzD) hzi hδ
  obtain ⟨p, hp⟩ := pre_land hΦ ⟨_, hb⟩ n y hyb
  exact ⟨p, y, hp, by_contra fun h => h1 (mem_ball_iff_norm.2 hy) ⟨ld_mem hΦ hp, h⟩⟩

/-- finitely many rays land at a point that is mapped to a repelling periodic point -/
lemma fin_rays (hΦ : Boettcher c Φ) {l n : ℕ} (hn : 0 < n)
    (hp : (f c)^[n] ((f c)^[l] v) = (f c)^[l] v)
    (hr : 1 < ‖deriv (f c)^[n] ((f c)^[l] v)‖) :
    ∃ F : Set ℝ,
      F.Finite ∧
        ∀ θ,
          Ld (Crossing.rayG Φ) θ v →
            ∃ φ ∈ F, ∃ m : ℤ, θ = φ + m ∧ Ld (Crossing.rayG Φ) φ v :=
  by
  have hF := finite_rays hΦ RayL.janiszewski Flw.flower hn hp (Or.inl hr)
  refine
    ⟨_, (hF.prod (finite_Icc (0 : ℤ) (2 ^ l))).image fun q : ℝ × ℤ => (q.1 + q.2) / 2 ^ l,
      fun θ hθ => ?_⟩
  have h1 := ld_int hΦ hθ (-⌊θ⌋)
  have e : θ + ((-⌊θ⌋ : ℤ) : ℝ) = Int.fract θ := by rw [Int.fract]; push_cast; ring
  rw [e] at h1
  have h2 := (boe_dyn hΦ).ld_iter h1 l
  have h3 := ld_int hΦ h2 (-⌊2 ^ l * Int.fract θ⌋)
  have e' :
    2 ^ l * Int.fract θ + ((-⌊2 ^ l * Int.fract θ⌋ : ℤ) : ℝ) =
      Int.fract (2 ^ l * Int.fract θ) :=
    by have := Int.fract_add_floor (2 ^ l * Int.fract θ); push_cast; linarith
  rw [e'] at h3
  have hpos : (0 : ℝ) < 2 ^ l := by positivity
  refine
    ⟨Int.fract θ,
      ⟨(Int.fract (2 ^ l * Int.fract θ), ⌊2 ^ l * Int.fract θ⌋),
        ⟨⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, h3⟩,
          Int.floor_nonneg.2 (mul_nonneg hpos.le (Int.fract_nonneg _)), ?_⟩,
        ?_⟩,
      ⌊θ⌋, (Int.fract_add_floor θ).symm, h1⟩
  · have h4 : (⌊2 ^ l * Int.fract θ⌋ : ℝ) ≤ ((2 ^ l : ℤ) : ℝ) :=
      by
      push_cast
      exact (Int.floor_le _).trans (mul_le_of_le_one_right hpos.le (Int.fract_lt_one _).le)
    exact_mod_cast h4
  · beta_reduce; rw [Int.fract_add_floor]; field_simp

/-- **[McM94, Corollary 6.7]**: the rays at a point that is mapped to a repelling periodic point
separate the components of the rest of the filled Julia set. -/
theorem sepFact : ∀ a ∈ M, StarRot.SepFact Btt.Rb a := by
  intro a ha v hv hvi l n hn hp hr x hx w hw hxw hS
  have hΦ := Btt.boett ha
  have h0 := Btt.Gr_M ha
  have X := boe_dyn hΦ
  have hKf : fill a = KJ a := MLC.MFacts.fill_eq a
  rw [hKf] at hv hvi hx hw hxw
  set r := Crossing.rayG fun w => Btt.Yb w a with hr'
  set K := KJ a with hK
  set T := star Btt.Rb a v with hT
  have hTm : ∀ z, z ∈ T ↔ z = v ∨ ∃ θ t, 0 < t ∧ Ld r θ v ∧ z = r θ t := fun z => Iff.rfl
  -- the star is closed and meets `K` only at `v`
  have hTK : ∀ z ∈ K, z ∈ T → z = v := fun z hz h => by
    rcases (hTm z).1 h with h | ⟨θ, t, ht, -, rfl⟩
    exacts [h, absurd hz (X.esc θ t ht)]
  have hTc : IsClosed T := by
    obtain ⟨F, hF, h1⟩ := fin_rays hΦ hn hp hr
    have e : T = {v} ∪ ⋃ φ ∈ {φ | φ ∈ F ∧ Ld r φ v}, ry r v φ := by
      ext z; rw [hTm]; constructor
      · rintro (h | ⟨θ, t, ht, h2, rfl⟩)
        · exact Or.inl h
        · obtain ⟨φ, hφ, m, rfl, h3⟩ := h1 θ h2
          exact Or.inr (mem_iUnion₂.2 ⟨φ, ⟨hφ, h3⟩, Or.inr ⟨t, ht, (X.add φ m ht).symm⟩⟩)
      · rintro (h | h)
        · exact Or.inl h
        · obtain ⟨φ, ⟨-, h2⟩, h | ⟨t, ht, rfl⟩⟩ := mem_iUnion₂.1 h
          exacts [Or.inl h, Or.inr ⟨φ, t, ht, h2, rfl⟩]
    rw [e]
    exact isClosed_singleton.union ((hF.subset (show {φ | φ ∈ F ∧ Ld r φ v} ⊆ F from fun φ h =>
        h.1)).isClosed_biUnion fun φ (h : φ ∈ F ∧ Ld r φ v) => X.ry_closed h.2)
  set S := connectedComponentIn Tᶜ x with hSd
  have hSo : IsOpen S := hTc.isOpen_compl.connectedComponentIn
  have hST : S ⊆ Tᶜ := connectedComponentIn_subset _ _
  have hxS : x ∈ S := mem_connectedComponentIn fun h => hx.2 (hTK x hx.1 h)
  have hvS : v ∉ S := fun h => hST h ((hTm v).2 (Or.inl rfl))
  refine hxw ((?_ : IsPreconnected (K ∩ S)).subset_connectedComponentIn ⟨hx.1, hxS⟩
      (show K ∩ S ⊆ K \ {v} from fun z hz => ⟨hz.1, fun h => hvS ((show z = v from h) ▸ hz.2)⟩)
      ⟨hw.1, hS⟩)
  by_contra hcon
  rw [isPreconnected_closed_iff] at hcon; push Not at hcon
  obtain ⟨t, t', ht, ht', hs, h1, h2, h3⟩ := hcon
  have hdis : ∀ z ∈ K ∩ S, z ∈ t → z ∉ t' := fun z hz h4 h5 => by
    have : z ∈ (K ∩ S) ∩ (t ∩ t') := ⟨hz, h4, h5⟩
    rw [h3] at this; exact this
  have hKc : IsClosed K := KJ_closed a
  have hDc : IsClosed (K ∩ S ∪ {v}) := by
    have e : K ∩ S ∪ {v} = K ∩ closure S ∪ {v} := by
      ext z; constructor
      · rintro (h | h); exacts [Or.inl ⟨h.1, subset_closure h.2⟩, Or.inr h]
      · rintro (h | h)
        · by_cases e : z = v
          exacts [Or.inr e, Or.inl ⟨h.1, comp_rel_closed h.2 fun h4 => e (hTK z h.1 h4)⟩]
        · exact Or.inr h
    rw [e]; exact (hKc.inter isClosed_closure).union isClosed_singleton
  have mk : ∀ s s' : Set ℂ, IsClosed s → IsClosed s' → K ∩ S ⊆ s ∪ s' → (∀ z ∈ K ∩ S,
      z ∈ s → z ∉ s') → Pc K v (K ∩ S ∩ s) := fun s s' hs hs' h4 h5 => {
    sub := fun _ hz => hz.1.1
    nb := fun hz => hvS hz.1.2
    cl := by
      have e : K ∩ S ∩ s ∪ {v} = (K ∩ S ∪ {v}) ∩ s ∪ {v} := by
        ext z; constructor
        · rintro (h | h); exacts [Or.inl ⟨Or.inl h.1, h.2⟩, Or.inr h]
        · rintro (⟨h | h, h6⟩ | h); exacts [Or.inl ⟨h, h6⟩, Or.inr h, Or.inr h]
      rw [e]; exact (hDc.inter hs).union isClosed_singleton
    op := by
      have e : K \ (K ∩ S ∩ s) = (K ∩ Sᶜ) ∪ ((K ∩ S ∪ {v}) ∩ s') := by
        ext z; constructor
        · rintro ⟨h6, h7⟩
          by_cases h8 : z ∈ S
          · exact Or.inr ⟨Or.inl ⟨h6, h8⟩, (h4 ⟨h6, h8⟩).resolve_left fun h9 => h7 ⟨⟨h6, h8⟩, h9⟩⟩
          · exact Or.inl ⟨h6, h8⟩
        · rintro (h | ⟨h | h, h6⟩)
          · exact ⟨h.1, fun h7 => h.2 h7.1.2⟩
          · exact ⟨h.1, fun h7 => h5 z h h7.2 h6⟩
          · rw [show z = v from h]; exact ⟨hv, fun h7 => hvS h7.1.2⟩
      rw [e]; exact (hKc.inter hSo.isClosed_compl).union (hDc.inter hs') }
  have p1 := mk t t' ht ht' hs hdis
  have p2 := mk t' t ht' ht (by rwa [union_comm t' t]) fun z hz h4 h5 => hdis z hz h5 h4
  obtain ⟨θ₁, y₁, l1, m1⟩ := exists_ld hΦ h0 hv hvi p1 h1
  obtain ⟨θ₀, y₂, l0, m2⟩ := exists_ld hΦ h0 hv hvi p2 h2
  have hne : y₁ ≠ y₂ := fun e => hdis y₁ m1.1 m1.2 (e ▸ m2.2)
  obtain ⟨θ₂, l2, k1, k2⟩ : ∃ θ₂, Ld r θ₂ y₂ ∧ θ₁ < θ₂ ∧ θ₂ < θ₁ + 1 := by
    have l2 := ld_int hΦ l0 (-⌊θ₀ - θ₁⌋)
    have e : θ₀ + ((-⌊θ₀ - θ₁⌋ : ℤ) : ℝ) = θ₁ + Int.fract (θ₀ - θ₁) :=
        by rw [Int.fract]; push_cast; ring
    rw [e] at l2
    refine ⟨_, l2, lt_of_le_of_ne (by linarith [Int.fract_nonneg (θ₀ - θ₁)]) fun h => hne ?_,
        by linarith [Int.fract_lt_one (θ₀ - θ₁)]⟩
    rw [← h] at l2; exact tendsto_nhds_unique l1 l2
  have l3 := ld_int hΦ l1 1
  rw [Int.cast_one] at l3
  obtain ⟨α, hα, hαl⟩ := exists_ray hΦ hv p1 k1 l1 l2 m1 (fun h => hdis y₂ m2.1 h.2 m2.2)
      fun h => p2.nb (h ▸ m2)
  obtain ⟨β, hβ, hβl⟩ := exists_ray hΦ hv p2 k2 l2 l3 m2 (fun h => hdis y₁ m1.1 m1.2 h.2)
      fun h => p1.nb (h ▸ m1)
  -- the rays of `D₁`, `D₂` are in `S`
  have hray : ∀ θ y, Ld r θ y → y ∈ K ∩ S → r θ 1 ∈ S := fun θ y h h4 => by
    have h5 : ry r y θ ⊆ Tᶜ := by
      rintro z (h6 | ⟨t, ht, rfl⟩) h7
      · rw [show z = y from h6] at h7; exact hST h4.2 h7
      · rcases (hTm _).1 h7 with h8 | ⟨φ, t', ht', h8, h9⟩
        · exact X.esc θ t ht (h8 ▸ hv)
        · obtain ⟨-, m, rfl⟩ := (X.inj θ φ t t' ht ht').1 h9
          have h10 : Ld r θ v := by have := X.ld_add (-m) h8; push_cast at this; rwa
              [add_neg_cancel_right] at this
          exact hvS (tendsto_nhds_unique h h10 ▸ h4.2)
    have h6 := (X.ry_conn h).subset_connectedComponentIn (Or.inl rfl) h5
    rw [← connectedComponentIn_eq h4.2] at h6
    exact h6 (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
  refine StarRot.Ex.sep X.toEx RayL.janiszewski hαl hβl (fun θ t ht h => X.esc θ t ht (h ▸ hv))
      (hα.2.trans hβ.1) (by linarith [hα.1, hβ.2]) (α := θ₂) (β := θ₁ + 1) ⟨hα.2, hβ.1⟩ ⟨hβ.2,
      by linarith [hα.1]⟩
    one_pos one_pos isPreconnected_connectedComponentIn (hray _ _ l2 m2.1) (hray _ _ l3 m1.1)
        fun z hz h => hST hz ?_
  rcases h with (h | ⟨t, ht, rfl⟩) | (h | ⟨t, ht, rfl⟩)
  exacts [(hTm _).2 (Or.inl h), (hTm _).2 (Or.inr ⟨α, t, ht, hαl, rfl⟩), (hTm _).2 (Or.inl h),
      (hTm _).2 (Or.inr ⟨β, t, ht, hβl, rfl⟩)]

end MLC.TnN
