/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlB
public import LeanPool.MandelbrotLocalConnectivity.CoverFacts
public import LeanPool.MandelbrotLocalConnectivity.PwE

/-!
# Waves, E2: the collar of a continuum in an annular cover

`P` is the annular cover of `Y` at the continuum `K`, and `A ⊇ K` is a full continuum in an open
set `O` with `O ∖ K ⊆ Y`. The part of the strip over a small neighbourhood `N` of `A` that is
reached from
the lower line is a strip again, of period 1:

* `exists_disk`: a full continuum has small neighbourhoods that are simply connected (open,
  connected, bounded, `Hull`);
* **`AC.collar_int`**: `N` and an open part `V` of the strip that contains the low points, with: a
  connected set over `N` that meets `V` is in `V`, and two points of `V` over the same point
  differ by an integer.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.CoverFacts
open MLC.Funnel MLC.Annul
open MLC.Unif (Hull)

/-- a full continuum has small simply connected neighbourhoods -/
lemma exists_disk {A O : Set ℂ} (hA : IsCompact A) (hAc : IsConnected A)
    (hAf : IsPreconnected Aᶜ) (hAn : A.Nontrivial) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ N, IsOpen N ∧ IsConnected N ∧ Bornology.IsBounded N ∧ Hull N ∧ A ⊆ N ∧ N ⊆ O :=
  by
  obtain ⟨φ, Θ, X⟩ :=
    extRiemann (Unif.riemannMapping Uz.planeUnif schoenflies) A hA hAc hAf hAn
  obtain ⟨η, h1, h2⟩ := X.Wn_sub hO hAO
  have hN := X.isOpen_Wn h1
  have hAN : A ⊆ Wn A Θ η := sub_Wn η
  have e1 : (1 : ℝ) < Real.exp η := Real.one_lt_exp_iff.2 h1
  have cφ :
    ∀ T : Set ℂ,
      (∀ w ∈ T, 1 < ‖exp w‖) →
        IsPreconnected T → IsPreconnected ((fun w => φ (exp w)) '' T) :=
    fun T hT hc => hc.image _ (X.φ_diff.continuousOn.comp continuous_exp.continuousOn hT)
  have hbd : Bornology.IsBounded (Wn A Θ η) :=
    by
    have h3 : ∀ᶠ u in Bornology.cobounded ℂ, Real.exp η < ‖Θ u‖ :=
      X.Θ_inf.eventually (tendsto_norm_cobounded_atTop.eventually_gt_atTop _)
    have h4 : ∀ᶠ u in Bornology.cobounded ℂ, u ∈ Aᶜ :=
      Bornology.isBounded_def.1 hA.isBounded
    refine Bornology.isBounded_def.2 ?_
    filter_upwards [h3, h4] with u a b h using absurd (h b) (not_lt.2 a.le)
  refine
    ⟨Wn A Θ η, hN, ⟨hAc.nonempty.mono hAN, ?_⟩, hbd, fun Q hQN hQ x hxQ hxb => ?_, hAN, h2⟩
  · -- connected
    set R : Set ℂ := (fun w => φ (exp w)) '' {w | 0 < w.re ∧ w.re < η} with hR
    have hRc : IsPreconnected R :=
      cφ _ (fun w hw => by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hw.1)
        (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt η)).isPreconnected)
    have eN : Wn A Θ η = A ∪ R := by
      ext u; constructor
      · intro hu
        by_cases h : u ∈ A
        · exact .inl h
        · obtain ⟨ζ, z1, z2, z3⟩ := X.exists_log_coord h
          exact .inr ⟨ζ, ⟨z1, (X.mem_Wn z1).1 (by rwa [z2])⟩, z2⟩
      · rintro (h | ⟨w, hw, rfl⟩)
        exacts [hAN h, (X.mem_Wn hw.1).2 hw.2]
    obtain ⟨a, ha⟩ : (frontier A).Nonempty :=
      by
      by_contra! h
      rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 h) with h | h
      · exact hAc.nonempty.ne_empty h
      · exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ hA.isBounded)
    have haA : a ∈ A := hA.isClosed.frontier_subset ha
    have haR : a ∈ closure R := by
      rw [mem_closure_iff_nhds]
      intro t ht
      have h3 : a ∈ closure Aᶜ := by rw [frontier_eq_closure_inter_closure] at ha; exact ha.2
      obtain ⟨u, ⟨u1, u2⟩, u3⟩ :=
        mem_closure_iff_nhds.1 h3 _ (inter_mem ht (hN.mem_nhds (hAN haA)))
      rw [eN] at u2
      exact ⟨u, u1, u2.resolve_left u3⟩
    have h5 : IsPreconnected (insert a R) :=
      hRc.subset_closure (subset_insert _ _) (insert_subset haR subset_closure)
    have h6 := hAc.isPreconnected.union a haA (mem_insert a R) h5
    rw [eN]; convert h6 using 1
    rw [union_insert, insert_eq_of_mem (Or.inl haA)]
  · -- no holes
    by_contra hx
    have hxA : x ∉ A := fun h => hx (hAN h)
    set R : Set ℂ := (fun w => φ (exp w)) '' {w | η ≤ w.re} with hR
    have hRe : ∀ w : ℂ, η ≤ w.re → 1 < ‖exp w‖ := fun w hw => by
      rw [Complex.norm_exp]
      exact Real.one_lt_exp_iff.2 (h1.trans_le hw)
    have hRc : IsPreconnected R := cφ _ hRe (convex_halfSpace_re_ge η).isPreconnected
    have hRQ : R ⊆ Qᶜ := by
      rintro _ ⟨w, hw, rfl⟩ h
      exact absurd ((X.mem_Wn (h1.trans_le hw)).1 (hQN h)) (not_lt.2 hw)
    have hxR : x ∈ R :=
      by
      obtain ⟨ζ, z1, z2, z3⟩ := X.exists_log_coord hxA
      exact ⟨ζ, not_lt.1 fun h => hx (by rw [← z2]; exact (X.mem_Wn z1).2 h), z2⟩
    have h3 := hxb.subset (hRc.subset_connectedComponentIn hxR hRQ)
    obtain ⟨B, hB⟩ := h3.exists_norm_le
    have h4 : Tendsto (fun s : ℝ => ‖φ (exp (s : ℂ))‖) atTop atTop :=
      by
      refine
        tendsto_norm_cobounded_atTop.comp
          (X.φ_inf.comp (tendsto_norm_atTop_iff_cobounded.1 ?_))
      simpa [Complex.norm_exp] using Real.tendsto_exp_atTop
    obtain ⟨s, s1, s2⟩ := ((h4.eventually_gt_atTop B).and (eventually_ge_atTop η)).exists
    exact absurd (hB _ ⟨(s : ℂ), by simpa using s2, rfl⟩) (not_le.2 s1)

/-- **The collar.** -/
theorem AC.collar_int {K A O Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (B : AC K Y P h)
    (hKY : Disjoint K Y) (hK : IsCompact K) (hKc : IsConnected K) (hKf : IsPreconnected Kᶜ)
    (hKn : K.Nontrivial) (hA : IsCompact A) (hAc : IsConnected A) (hAf : IsPreconnected Aᶜ)
    (hKA : K ⊆ A) (hO : IsOpen O) (hAO : A ⊆ O) (hOY : O \ K ⊆ Y) :
    ∃ N,
      IsOpen N ∧
        A ⊆ N ∧
          N ⊆ O ∧
            ∃ V ⊆ S h,
              ∃ ε > 0,
                (∀ w ∈ S h, w.im < ε → w ∈ V) ∧
                  (∀ X ⊆ S h, IsPreconnected X → MapsTo P X N → (X ∩ V).Nonempty → X ⊆ V) ∧
                    ∀ z ∈ V, ∀ z' ∈ V, P z = P z' → ∃ m : ℤ, z' = z + m :=
  by
  obtain ⟨N, n1, n2, n3, n4, n5, n6⟩ := exists_disk hA hAc hAf (hKn.mono hKA) hO hAO
  have hKN := hKA.trans n5
  obtain ⟨h', Q, -, C⟩ :=
    Pw.exists_annular_family n1 n2 n3 (ι := Unit) (K := fun _ => K) (fun _ => hK)
      (fun _ => hKc) (fun _ => hKf) (fun _ => hKn) (fun i j hij => absurd rfl hij)
      (fun _ => hKN) ()
  rw [iUnion_const] at C
  have fib := Fl.ann n1 n2 n3 n4 hKN hK hKc hKf hKn C
  have hNY : N \ K ⊆ Y := fun u hu => hOY ⟨n6 hu.1, hu.2⟩
  obtain ⟨J, j, hJ⟩ :=
    B.lift_LM hKY C.h_pos C.diff.continuousOn (fun z hz => hNY (C.maps hz)) C.period C.low
      C.inj C.onto ⟨1, one_pos, C.diff.mono inter_subset_left⟩
  have hh := B.h_pos
  have jp : ∀ z ∈ S h', ∀ n : ℤ, J (z + n) = J z + n := fun z hz n => by
    rw [Funnel.per_int j.period hz, mul_one]
      -- the points of the strip over `N`
  set W : Set ℂ := S h ∩ P ⁻¹' N with hW
  have hWo : IsOpen W := B.diff.continuousOn.isOpen_inter_preimage (isOpen_S h) n1
  have hWm : MapsTo P W (N \ K) := fun w hw =>
    ⟨hw.2, fun h => disjoint_left.1 hKY h (B.maps hw.1)⟩
  have key :
    ∀ w ∈ W,
      ∃ r > 0, ball w r ⊆ W ∧ ((ball w r ∩ J '' S h').Nonempty → ball w r ⊆ J '' S h') :=
    fun w hw => by
    obtain ⟨r, r1, r2⟩ := Metric.isOpen_iff.1 hWo w hw
    refine ⟨r, r1, r2, ?_⟩
    rintro ⟨_, hy, a, ha, rfl⟩
    obtain ⟨G, g1, g2, g3, g4⟩ :=
      C.lift _ (convex_ball w r) P (B.diff.continuousOn.mono fun u hu => (r2 hu).1)
        (fun u hu => hWm (r2 hu)) _ hy a ha (hJ a ha).symm
    have :=
      B.uniq (convex_ball w r).isPreconnected (f := fun u => J (G u)) (g := id)
        (j.cont.comp g1 g2) continuousOn_id (fun u hu => j.maps (g2 hu))
        (fun u hu => by rw [hJ _ (g2 hu), g3 u hu]; rfl) hy (by rw [g4]; rfl)
    exact fun u hu => ⟨G u, g2 hu, this u hu⟩
  have inI : ∀ X ⊆ W, IsPreconnected X → (X ∩ J '' S h').Nonempty → X ⊆ J '' S h' :=
    fun X hX hXc hXI =>
    by
    set U₁ : Set ℂ := {w | ∃ r > 0, ball w r ⊆ J '' S h'}
    set U₂ : Set ℂ := {w | ∃ r > 0, Disjoint (ball w r) (J '' S h')}
    have op :
      ∀ p : Set ℂ → Prop,
        (∀ a b, a ⊆ b → p b → p a) → IsOpen {w : ℂ | ∃ r > 0, p (ball w r)} :=
      fun p hp =>
      Metric.isOpen_iff.2 fun w ⟨r, r1, r2⟩ =>
        ⟨r / 2, by positivity, fun u hu =>
          ⟨r / 2, by positivity,
            hp _ _ (ball_subset_ball' (by have := mem_ball.1 hu; linarith)) r2⟩⟩
    have a1 : U₁ ⊆ J '' S h' := fun w ⟨r, r1, r2⟩ => r2 (mem_ball_self r1)
    have a2 : ∀ w ∈ U₂, w ∉ J '' S h' := fun w ⟨r, r1, r2⟩ =>
      disjoint_left.1 r2 (mem_ball_self r1)
    refine
      (hXc.subset_left_of_subset_union
            (op (fun s => s ⊆ J '' S h') fun a b hab h => hab.trans h)
            (op (fun s => Disjoint s (J '' S h')) fun a b hab h => h.mono_left hab)
            (disjoint_left.2 fun w h1 h2 => a2 w h2 (a1 h1)) (fun w hw => ?_) ?_).trans
        a1
    · obtain ⟨r, r1, r2, r3⟩ := key w (hX hw)
      by_cases h : (ball w r ∩ J '' S h').Nonempty
      · exact .inl ⟨r, r1, r3 h⟩
      · exact .inr ⟨r, r1, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)⟩
    · obtain ⟨w, w1, w2⟩ := hXI
      obtain ⟨r, r1, r2, r3⟩ := key w (hX w1)
      exact
        ⟨w, w1, r, r1, r3 ⟨w, mem_ball_self r1, w2⟩⟩
          -- the low points
  obtain ⟨ε₁, e1, e2⟩ := B.low N n1 hKN
  obtain ⟨ε₂, e3, e4⟩ := j.onto 1 one_pos
  set ε := min (min ε₁ ε₂) h with hε
  have hε0 : 0 < ε := lt_min (lt_min e1 e3) hh
  have hεh : ε ≤ h := min_le_right _ _
  have hSW : S ε ⊆ W := fun w hw =>
    ⟨S_mono hεh hw,
      e2 w (S_mono hεh hw) (hw.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩
  have hw₀ : ((ε / 2 : ℝ) : ℂ) * I ∈ S ε := by
    constructor <;> simp only [im_ofReal_mul, I_im, mul_one] <;> linarith
  set w₀ := ((ε / 2 : ℝ) : ℂ) * I
  have hSV : S ε ⊆ connectedComponentIn W w₀ :=
    (convex_S ε).isPreconnected.subset_connectedComponentIn hw₀ hSW
  have hVW : connectedComponentIn W w₀ ⊆ W := connectedComponentIn_subset _ _
  have hVI : connectedComponentIn W w₀ ⊆ J '' S h' :=
    inI _ hVW isPreconnected_connectedComponentIn
      (by
        obtain ⟨z, hz, -, e⟩ :=
          e4 w₀ (S_mono hεh hw₀)
            (hw₀.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        exact ⟨w₀, hSV hw₀, z, hz, e⟩)
  refine
    ⟨N, n1, n5, n6, connectedComponentIn W w₀, hVW.trans inter_subset_left, ε, hε0,
      fun w hw h1 => hSV ⟨hw.1, h1⟩, ?_, ?_⟩
  · rintro X hX hXc hXN ⟨u, u1, u2⟩
    rw [connectedComponentIn_eq u2]
    exact hXc.subset_connectedComponentIn u1 fun w hw => ⟨hX hw, hXN hw⟩
  · intro z hz z' hz' e
    obtain ⟨a, ha, rfl⟩ := hVI hz
    obtain ⟨b, hb, rfl⟩ := hVI hz'
    rw [hJ a ha, hJ b hb] at e
    obtain ⟨m, rfl⟩ := fib a ha b hb e
    exact ⟨m, jp a ha m⟩

end MLC.CoverFacts
