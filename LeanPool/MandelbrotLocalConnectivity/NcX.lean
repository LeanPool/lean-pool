/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcW
public import LeanPool.MandelbrotLocalConnectivity.PnK
public import LeanPool.MandelbrotLocalConnectivity.NcO

/-!
# The statements on stars: `IslCount`, `OnePc`, `NearAt`, `GoodAt`

`notes-review/AL-blueprint-C.md`, section 3.

* `little_deg`: near the little set `L t i` the map `𝐟^t` is at most `2^k` to one, `k` = the
  number of times `< t` at which `i` passes `0`.
* `islCount` (S4), from `liftCount`.
* `Lvl`: the little sets of level 0 in the plane. `onePc` (9.2), from `Nc.inner`; `nearAt`, from
  `Pn.lifted_star`; `goodAt` (B9), from `Pn.star_lift`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.Surf MLC.CanonProof MLC.Tw MLC.Fl MLC.Pn

/-! ## 1. The degree at an island -/
section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  (T : Tower p U C fs is) (H : Little U C L fs is)
include T H

theorem little_deg (t : ℕ) :
    ∀ i : ZMod p,
      ∃ (k : ℕ) (O : Set ℂ),
        k * p + (-i).val ≤ t + (p - 1) ∧
          IsOpen O ∧
            L t i ⊆ O ∧ O ⊆ U t ∧ ∀ w, {z ∈ O | ft fs 0 t z = w}.encard ≤ (2 ^ k : ℕ) :=
  by
  have hp : 0 < p := NeZero.pos p
  induction t with
  | zero =>
    intro i
    refine
      ⟨0, U 0, by have := (-i).val_lt; omega, T.opn 0, H.sub' 0 i, Subset.rfl, fun w => ?_⟩
    simp only [ft_zero, pow_zero, Nat.cast_one]
    exact encard_le_one_iff.2 fun a b ha hb => ha.2.trans hb.2.symm
  | succ t ih =>
    intro i
    obtain ⟨k, O, k1, o1, o2, o3, o4⟩ := ih (i + 1)
    have hc : ContinuousOn (fs t) (U (t + 1)) := (T.f_holo t).continuousOn
    have hL : MapsTo (fs t) (L (t + 1) i) (L t (i + 1)) := fun z hz =>
      H.cyc t i ▸ mem_image_of_mem _ hz
    have ft' : ∀ z, ft fs 0 (t + 1) z = ft fs 0 t (fs t z) := fun z => by
      rw [ft_succ, zero_add]
    by_cases hi : i = 0
    · subst hi
      refine
        ⟨k + 1, U (t + 1) ∩ fs t ⁻¹' O, ?_, hc.isOpen_inter_preimage (T.opn _) o1,
          fun z hz => ⟨H.sub' _ _ hz, o2 (hL hz)⟩, inter_subset_left, fun w => ?_⟩
      · have h1 : (-(0 + 1) : ZMod p).val = p - 1 :=
          by
          rw [zero_add]
          obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
          simp
        rw [h1] at k1
        rw [neg_zero, ZMod.val_zero, add_mul]; omega
      · refine
          (encard_le_encard fun z hz => ?_).trans
            ((fib_comp (T.f_two t) (o4 w)).trans (le_of_eq (by rw [pow_succ])))
        exact ⟨hz.1.1, hz.1.2, by rw [← ft' z]; exact hz.2⟩
    · obtain ⟨V, v1, v2⟩ :=
        (H.inj t i hi).exists_mem_nhdsSet (H.cpt _ _)
          (fun z hz => hc.continuousAt ((T.opn _).mem_nhds (H.sub' _ _ hz))) fun z hz =>
          by
          have hd : deriv (fs t) z ≠ 0 := fun h0 =>
            disjoint_left.1 (H.off (t + 1) 0 i (Ne.symm hi))
              (T.f_crit t ⟨H.sub' _ _ hz, h0⟩) hz
          have h2 :=
            ((T.f_holo t).analyticAt
                  ((T.opn _).mem_nhds
                    (H.sub' _ _ hz))).hasStrictDerivAt.hasStrictFDerivAt_equiv
              hd
          exact
            ⟨_,
              (h2.toOpenPartialHomeomorph _).open_source.mem_nhds
                h2.mem_toOpenPartialHomeomorph_source,
              (h2.toOpenPartialHomeomorph _).injOn⟩
      obtain ⟨V', w1, w2, w3⟩ := mem_nhdsSet_iff_exists.1 v1
      refine
        ⟨k, (U (t + 1) ∩ fs t ⁻¹' O) ∩ V', ?_,
          (hc.isOpen_inter_preimage (T.opn _) o1).inter w1, fun z hz =>
          ⟨⟨H.sub' _ _ hz, o2 (hL hz)⟩, w2 hz⟩, fun z hz => hz.1.1, fun w => ?_⟩
      · have h1 : (-i).val = (-(i + 1)).val + 1 :=
          by
          have h2 : -i ≠ 0 := neg_ne_zero.2 hi
          have h3 : -(i + 1) = -i - 1 := by ring
          have h4 : 0 < (-i).val :=
            Nat.pos_of_ne_zero fun h => h2 ((ZMod.val_eq_zero _).1 h)
          have h5 : (((-i).val - 1 : ℕ) : ZMod p) = -i - 1 := by
            rw [Nat.cast_sub h4, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [h3, ← h5, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := (-i).val_lt; omega)];
          omega
        omega
      · have h1 : ∀ w, {z ∈ V' ∩ U (t + 1) | fs t z = w}.encard ≤ (1 : ℕ) := fun w =>
          encard_le_one_iff.2 fun a b ha hb =>
            v2 (w3 ha.1.1) (w3 hb.1.1) (ha.2.trans hb.2.symm)
        refine
          (encard_le_encard fun z hz => ?_).trans
            ((fib_comp h1 (o4 w)).trans (le_of_eq (by rw [mul_one])))
        exact ⟨⟨hz.1.2, hz.1.1.1⟩, hz.1.1.2, by rw [← ft' z]; exact hz.2⟩

/-- at the time `s p` the degree at the island `i` is at most `2^s` -/
theorem isl_deg (s : ℕ) (i : ZMod p) :
    ∃ O,
      IsOpen O ∧
        Fl.Isl U C fs (s * p) i ⊆ O ∧
          ∀ w, {z ∈ O | ft fs 0 (s * p) z = w}.encard ≤ (2 ^ s : ℕ) :=
  by
  obtain ⟨k, O, k1, o1, o2, -, o4⟩ := little_deg T H (s * p) i
  have hp : 0 < p := NeZero.pos p
  have h1 : k ≤ s := by
    by_contra h
    have : (s + 1) * p ≤ k * p := Nat.mul_le_mul_right p (by omega)
    rw [add_mul] at this; omega
  refine
    ⟨O, o1, ?_, fun w => (o4 w).trans (by exact_mod_cast Nat.pow_le_pow_right two_pos h1)⟩
  rw [isl_eq T H]; exact inter_subset_left.trans o2
end

/-! ## 2. (S4) -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z I : Set ℂ} {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {fs is : ℕ → ℂ → ℂ} {Θs : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {D : Canon (U 0) (C 0) (fun i => 1 / h i) 53} {E : D.Quads h P}
  {A : Fin D.m → CanonProof.Arc P h}

omit [NeZero q] in
/-- a lift that starts at the island `i` is a lift of the strip of `i` -/
lemma bot_end (T : Tower p U C fs is) (H : Little U C L fs is)
    (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) {t : ℕ}
    (ht : (t : ZMod p) = 0) {i j : ZMod p} {χ : ℂ → ℂ}
    (hχ : Lf (ft fs 0 t) (P j) (U t) (h j) χ) (hb : Bot (Fl.Isl U C fs t i) χ (h j)) :
    j = i := by
  by_contra hne
  obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
    SeparatedNhds.of_isCompact_isCompact ((T.holes 0).compact j) ((T.holes 0).compact i)
      ((T.holes 0).disj _ _ hne)
  obtain ⟨ε, e1, e2⟩ := (Sd.ac_of (T.holes 0) hA j).low O o1 o3
  obtain ⟨ε', e1', e2'⟩ :=
    hb (U t ∩ ft fs 0 t ⁻¹' O') ((ftH T t).continuousOn.isOpen_inter_preimage (T.opn t) o2)
      fun z hz =>
      ⟨isl_sub T H t i hz, o4 (by have := isl_maps T t i hz; rwa [ht, add_zero] at this)⟩
  obtain ⟨z, z1, z2⟩ := exists_low (hA j).pos (lt_min e1 e1')
  have h1 := (e2' z z1 (z2.trans_le (min_le_right _ _))).2
  rw [mem_preimage, hχ.2.2 z z1] at h1
  exact disjoint_left.1 o5 (e2 z z1 (z2.trans_le (min_le_left _ _))) h1

/-- **(S4)** -/
theorem islCount (W : Twr c r K a θ Z U C fs is Θs D E A) (H : Little U C L fs is)
    : IslCount r Z U C fs Θs A := by
  classical
  intro s i b
  have T := W.tower
  have ht : ((s * p : ℕ) : ZMod p) = 0 := by simp
  set Yb : Set ℂ := {y | SP r Z (U (s * p)) (Θs 0) (ft fs 0 (s * p)) A y b ∧ Tch r Z U C fs Θs (s
      * p) i y (A b)} with hS
  -- the other end of the strip
  have flip : ∀ {χ : ℂ → ℂ}, Lf (ft fs 0 (s * p)) (P (A b).e) (U (s * p)) (h (A b).e)
      χ → Lf (ft fs 0 (s * p)) (P (A b).f) (U (s * p)) (h (A b).f) fun z => χ ((A b).T' z) :=
      fun {χ} c1 =>
    ⟨c1.1.comp (A b).L.d'.continuousOn (A b).L.m', fun z hz => c1.2.1 ((A b).L.m' hz),
        fun z hz => (c1.2.2 _ ((A b).L.m' hz)).trans ((A b).L.symm.c z hz)⟩
  have flipB : ∀ {χ : ℂ → ℂ}, (∀ O, IsOpen O → Fl.Isl U C fs (s * p) i ⊆ O → ∃ ε > 0,
      ∀ z ∈ S (h (A b).e), ((A b).T z).im < ε → χ z ∈ O) → Bot (Fl.Isl U C fs (s * p) i)
      (fun z => χ ((A b).T' z)) (h (A b).f) := fun {χ} h1 O hO hIO => by
    obtain ⟨ε, e1, e2⟩ := h1 O hO hIO
    exact ⟨ε, e1, fun z hz hz' => e2 _ ((A b).L.m' hz) (by rwa [(A b).L.r z hz])⟩
  obtain ⟨O, o1, o2, o3⟩ := isl_deg T H s i
  have hd : ∀ z ∈ U (s * p), ft fs 0 (s * p) z ∈ U 0 \ ⋃ i, C 0 i → deriv (ft fs 0 (s * p))
      z ≠ 0 := fun z hz h => ftD T hz h.2
  have key : Yb.encard ≤ (2 ^ s : ℕ) := by
    rcases Yb.eq_empty_or_nonempty with h0 | ⟨y₀, y1, κ, -, X, -, -, -⟩
    · rw [h0]; simp
    have mid : ∀ y ∈ Yb, ∀ κ', StarPath r Z (Θs 0) (A b) (Θs 0 (ft fs 0 (s * p) y))
        κ' → κ' (1 / 2) = κ (1 / 2) := fun y hy κ' X' => by
      have h1 := mid_uniq W.nest (W.mrk 0) W.cov y1.1 y1.2.2.1 hy.1.2.2.1 X X'
      rw [← h1] at X'
      exact starMid W.nest (W.mrk 0) W.cov y1.2.2.1 X' X y1.1
    have m := X.maps half_mem
    by_cases he : (A b).e = i
    · refine (encard_le_encard fun y hy => ?_).trans (liftCount (W.cov _).pos (T.opn _) (ftH T _)
        hd (W.cov (A b).e).cover.1 o2 o1 o3 m)
      obtain ⟨κ', χ, X', c1, c2, c3 | c3⟩ := hy.2
      · exact ⟨χ, c1, c3, by rw [← mid y hy κ' X']; exact c2⟩
      · exact absurd ((bot_end T H W.cov ht (flip c1) (flipB c3)).trans he.symm) (Ne.symm y1.1)
    · refine (encard_le_encard fun y hy => ?_).trans (liftCount (W.cov _).pos (T.opn _) (ftH T _)
        hd (W.cov (A b).f).cover.1 o2 o1 o3 ((A b).L.m m))
      obtain ⟨κ', χ, X', c1, c2, c3 | c3⟩ := hy.2
      · exact absurd (bot_end T H W.cov ht c1 c3) he
      · exact ⟨_, flip c1, flipB c3, by rw [(A b).L.l _ m, ← mid y hy κ' X']; exact c2⟩
  have hf : Yb.Finite := finite_of_encard_le_coe key
  refine ⟨hf.toFinset, ?_, fun h1 h2 => ?_, fun y h1 h2 => hf.mem_toFinset.2 ⟨h1, h2⟩⟩
  · rw [hf.encard_eq_coe_toFinset_card] at key; exact_mod_cast key
  · rw [Set.Finite.toFinset_eq_empty, eq_empty_iff_forall_notMem]
    rintro y ⟨-, κ', χ, -, c1, -, c3 | c3⟩
    · exact h1 (bot_end T H W.cov ht c1 c3)
    · exact h2 (bot_end T H W.cov ht (flip c1) (flipB c3))
end

/-! ## 3. The inner stars -/

/--
the little sets of level 0, in the plane: in the filled Julia set, mapped into each other, and an
inner center is in those of its flowers (the hypotheses of `Pn.star_lift`)
-/
structure Lvl {p q : ℕ} [NeZero p] [NeZero q] (c : ℂ) (r : ℝ → ℝ → ℂ) (a : ZMod p → ℂ)
    (θ : Pt p q → ℝ) (Z I : Set ℂ) (Θ : ℂ → ℂ) (L : ZMod p → Set ℂ) : Prop where
  fil : ∀ i, Θ '' L i ⊆ fill c
  maps : ∀ i, MapsTo (f c) (Θ '' L i) (Θ '' L (i + 1))
  cen : ∀ z ∈ I, ∀ i, Gr.Adj r a θ Z z i → z ∈ Θ '' L i

section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z I : Set ℂ} {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {fs is : ℕ → ℂ → ℂ} {Θs : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {D : Canon (U 0) (C 0) (fun i => 1 / h i) 53} {E : D.Quads h P}
  {A : Fin D.m → CanonProof.Arc P h} (W : Twr c r K a θ Z U C fs is Θs D E A) {b₀ q₁ t₀ : ℕ}
  (S : Strs c r a θ Z I b₀ q₁ t₀)
include W S

/-- **9.2, one piece** -/
theorem onePc {N : ℕ} {G : Set (Fin D.m × ℝ)} {l : Fin D.m × ℝ → ℝ → ℂ} (H : Gd W N G l) :
    OnePc (q := q) r Z I U C fs is Θs A W.hp N G l t₀ :=
  by
  intro s hN hs z hz ℓ hℓ ⟨hne, κ, X⟩ y₀ y1 y2 w b hb one
  obtain ⟨a1, a2⟩ := adj_of_star W.nest (W.mrk 0) W.cov (S.sub hz) X hne
  subst y2
  obtain ⟨p1, p2, e, p3, p4, p5⟩ := hb
  have h1 :=
    (inner W.nest (W.tm t₀) W.cov y1 (S.sub hz) (S.fix _ hz).1 hne a1 a2
          (fun w' h3 h4 => S.sep _ hz _ a1 w' t₀ h3 h4)
          (fun w' h3 h4 => S.sep _ hz _ a2 w' t₀ h3 h4) (H.leaf t₀ s hN hs ℓ hℓ)).2
      w.1 w.2 e p1 p3 p4 fun s' u' e' g1 g2 g3 =>
      by
      obtain ⟨b', hb'⟩ := H.rel t₀ s hN ℓ hℓ (s', u') y₀ g1 p2 e' g2 g3
      exact congrArg Prod.fst (one _ _ hb')
  rcases p5 with p5 | p5
  · exact .inl ⟨p5.1.symm.trans h1.1, p5.2.1.symm.trans h1.2⟩
  · exact .inr ⟨p5.2.1.symm.trans h1.2, p5.1.symm.trans h1.1⟩

/-- the clauses `meet`, `near` of `Fl.Wave` -/
theorem nearAt (H : Little U C L fs is) (V : Lvl c r a θ Z I (Θs 0) (L 0)) :
    NearAt r Z I U C L Θs A := by
  intro z hz b ⟨hne, κ, X⟩
  obtain ⟨a1, a2⟩ := adj_of_star W.nest (W.mrk 0) W.cov (S.sub hz) X hne
  obtain ⟨y, hy, rfl⟩ := V.cen z hz _ a1
  obtain ⟨y', hy', e⟩ := V.cen _ hz _ a2
  have h1 : y' = y := (W.mrk 0).inj (H.sub' 0 _ hy') (H.sub' 0 _ hy) e
  obtain ⟨m, nr, -⟩ :=
    lifted_star (t := 0) W.nest (W.mrk 0) W.tower W.cov H (by simp) V.fil hne hy (h1 ▸ hy')
      (S.sub hz) X
  exact ⟨⟨_, m⟩, nr⟩

/-- **B9** -/
theorem goodAt (H' : Little U C L fs is) (V : Lvl c r a θ Z I (Θs 0) (L 0)) {N : ℕ}
    {G : Set (Fin D.m × ℝ)} {l : Fin D.m × ℝ → ℝ → ℂ} (H : Gd W N G l) :
    GoodAt (q := q) r Z I U C L fs is Θs E A W.hp N G l :=
  by
  intro s t' _ hN hs z hz b ⟨hne, κ, X⟩
  obtain ⟨a1, a2⟩ := adj_of_star W.nest (W.mrk 0) W.cov (S.sub hz) X hne
  have hf : (f c)^[s * p] z = z := by
    rw [mul_comm, iterate_mul]
    exact iterate_fixed (S.fix z hz).2 s
  obtain ⟨Pt, g1, g2⟩ :=
    star_lift W.nest W.tower H' W.mrk (fun t => (W.tm t).semi) V.fil V.maps W.cov W.is (t :=
      s * p) (by simp) hne (S.sub hz) (V.cen z hz _ a1) (V.cen z hz _ a2) hf X
  refine
    ⟨Pt, g1, fun ℓ hℓ hb y₀ y1 y2 one two =>
      g2 t' N hN ℓ (H.sub hℓ) hb (l ℓ) (H.crv ℓ hℓ) ?_ fun u v e y k1 k2 k3 k4 => ?_⟩
  · have h1 := H.leaf _ _ hN hs ℓ hℓ
    rwa [← show D.hs ℓ.1 = (A ℓ.1).e from (W.is ℓ.1).1, ←
      show D.ht ℓ.1 = (A ℓ.1).f from (W.is ℓ.1).2.1] at h1
  · obtain ⟨b₁, h1⟩ := H.rel _ _ hN ℓ hℓ (u, v) y k1 k3 e k2 k4
    obtain rfl := one _ _ _ h1
    refine ⟨y2, fun u' v' e' y' k1' k2' k3' k4' => ?_⟩
    obtain ⟨b₂, h2⟩ := H.rel _ _ hN ℓ hℓ (u', v') y' k1' k3' e' k2' k4'
    obtain rfl := one _ _ _ h2
    exact congrArg Prod.fst (two _ _ _ _ h1 h2)
end
end MLC.Nc
