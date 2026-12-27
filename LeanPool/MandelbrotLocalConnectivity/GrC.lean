/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaD
public import LeanPool.MandelbrotLocalConnectivity.GrA

/-! # An aligned class between two flowers has one center

Package T10 of `notes-review/AL-blueprint-B.md`, III.

* `no_sep`: if an aligned class joins two flowers, no third cusp separates them.
* `coStar`: **an aligned class between two flowers has a center that faces both, exactly one.**

*Proof of `no_sep`.* Let the rays `u`, `v` at the third cusp `b` separate the two flowers. The
curve crosses each of the two rays algebraically `0` times. So the change of `log (z - b)` along
it is that of a branch `L` cut at `u`, and that of a branch `L'` cut at `v` (`Ga.turn`).
But `L - L'` has different values on the two sides.
*Proof of `coStar`.* Call the flowers `A`, `B`. At most one center separates `A` from `B`: two
would be separated by a cusp, which is not a third one, and `A`, `B` are impossible too (`ord`).
By `sepF` there is one, `z`. Take a ray `x` at `z` and a ray `α` at `A` with none of these
between. If a ray in play is between,
take the center `w` nearest to `x` with such a ray; a cusp `b` separates `z` from `w`, and a
center `w'` separates `b` from `A`. It follows that `w'` separates `z` from `A`, and so `B` from
`A`, or `z` from both. Both are impossible. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Gr
open MLC.StarRot MLC.Prim MLC.Nc

variable {c : ℂ} {r : ℝ → ℝ → ℂ} {p q : ℕ} [NeZero p] [NeZero q] {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

section
variable (N : Nest c r p q K a θ Z)
include N

/-- **no third cusp separates two flowers that are joined by an aligned class** -/
theorem no_sep {σ : Cl p q} {γ : ℝ → ℂ} (h : InC r K a θ γ σ) (hσ : Okay σ) {j : ZMod p}
    (h1 : fl σ.k ≠ j) (h2 : fl σ.k' ≠ j) : ¬ SepA r (a j) (An r (a (fl σ.k))) (An r (a (fl σ.k')))
    := by
  rintro ⟨u, v, u1, v1, huv, hvu, h3, h4⟩
  have E := N.ex
  have H := N.toNestP
  obtain ⟨l, rfl, n, hn⟩ := N.all u j u1
  obtain ⟨l', hl', n', hn'⟩ := N.all v _ v1
  obtain ⟨m, hm⟩ := h3 _ (N.land σ.k)
  obtain ⟨m', hm'⟩ := h4 _ (N.land σ.k')
  have ha : a (fl l) ∈ Ga.Flw K (fl l) := Ga.mem_flw.2 ⟨l, rfl, N.mem l⟩
  have offW : ∀ i, fl i = fl l → ∀ w ∈ Ga.Wf r K θ i, w ∉ Ga.Flw K (fl l) ∧ w ∉ r (θ i)
      '' Ioi 0 := fun i hi w hw => by
    obtain ⟨G, g1, -, -, -, g5⟩ := Ga.wf_off H hw
    have g6 := disjoint_left.1 g5 g1
    exact ⟨fun h => g6 (Or.inl (hi ▸ h)), fun ⟨t, ht, e⟩ => g6 (Or.inr ⟨t, ht, e.symm⟩)⟩
  obtain ⟨L, d, hd, L1, L2, L3⟩ := Ga.cut E (Ga.flw_cpt H (fl l)) (Ga.flw_conn H _)
      (Ga.flw_sub H _) ha (N.land l)
  obtain ⟨L', d', -, L1', L2', -⟩ := Ga.cut E (Ga.flw_cpt H (fl l)) (Ga.flw_conn H _)
      (Ga.flw_sub H _) ha (hl' ▸ N.land l')
  obtain ⟨M, M1, M2⟩ := Ga.square h.1.cont (γ' := fun _ => a (fl l)) continuousOn_const fun s hs _
      _ => h.1.cusp s hs _
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have cL : ContinuousOn L (Ga.Wf r K θ l) := fun w hw => (L2 w (offW l rfl w hw).1 (offW l rfl w
      hw).2).continuousWithinAt
  have cL' : ContinuousOn L' (Ga.Wf r K θ l') := fun w hw => (L2' w (offW l' hl' w hw).1 (offW l'
      hl' w hw).2).continuousWithinAt
  have t1 := Ga.turn H h.1 h.2 (l := l) h1 h2 (Ga.okay_ex hσ h1 h2) ha cL (fun w hw => L1 w (offW
      l rfl w hw).1) (M := fun s => M (s, 0)) (by fun_prop) fun s hs => M2 s hs 0 m0
  have h1' : fl σ.k ≠ fl l' := by rwa [hl']
  have h2' : fl σ.k' ≠ fl l' := by rwa [hl']
  have t2 := Ga.turn H h.1 h.2 (l := l') h1' h2' (Ga.okay_ex hσ h1' h2') (hl' ▸ ha)
      cL' (fun w hw => L1' w (offW l' hl' w hw).1) (M := fun s => M (s, 0)) (by fun_prop)
      fun s hs => M2 s hs 0 m0
  set D : ℂ → ℂ := fun w => L w - L' w with hD
  have eD : ∀ w, w ∉ Ga.Flw K (fl l) → exp (D w) = 1 := fun w hw => by
    rw [hD, exp_sub, L1 w hw, L1' w hw, div_self]
    exact sub_ne_zero.2 fun e => hw (e ▸ ha)
  have esc : ∀ s, r s 1 ∉ Ga.Flw K (fl l) := fun s hs => E.esc s 1 one_pos (Ga.flw_sub H _ hs)
  -- from the ends to the circle
  have side : ∀ i, fl i ≠ fl l → ∀ w ∈ K i, ∀ m : ℤ, D w = D (r (θ i + m) 1) := fun i hi w hw m =>
      by
    rw [E.add _ _ one_pos]
    have s1 := Ga.fw_wf (r := r) (K := K) (θ := θ) hi
    have s2 := Ga.fw_wf (r := r) (K := K) (θ := θ) (l := l') (m := i) (by rwa [hl'])
    exact Ga.int_const (Ga.fw_conn H i) ((cL.mono s1).sub (cL'.mono s2)) 1 (fun w hw => eD w (offW
        l rfl w (s1 hw)).1) (Or.inl (Ga.mem_flw.2 ⟨i, rfl, hw⟩)) (Or.inr ⟨1, one_pos, rfl⟩)
  have key : D (r (θ σ.k + m) 1) = D (r (θ σ.k' + m') 1) := by
    rw [← side _ h1 _ h.1.start m, ← side _ h2 _ h.1.stop m', hD]
    linear_combination t1 - t2
  -- the two arcs
  have cr : Continuous fun x : ℝ => r x 1 := E.cont.comp_continuous (f := fun x : ℝ => (x,
      (1 : ℝ))) (by fun_prop) fun x => ⟨mem_univ _, mem_Ioi.2 one_pos⟩
  have nr : ∀ (i : Pt p q) (k : ℤ) (x : ℝ), x ≠ θ i + k → |x - (θ i + k)| < 1 → r x 1 ∉ r (θ i)
      '' Ioi 0 := by
    rintro i k x h5 h6 ⟨t, ht, e⟩
    rw [← E.add _ k ht] at e
    obtain ⟨-, k', hk'⟩ := (E.inj _ _ _ _ ht one_pos).1 e
    have := Ga.noint h6 hk'
    exact h5 (by simpa [this] using hk')
  have ct : ∀ x, x ≠ u → |x - u| < 1 → x ≠ v → |x - v| < 1 → ContinuousAt (fun x => D (r x 1))
      x := fun x a1 a2 a3 a4 =>
    ((L2 _ (esc x) (nr l n x (hn ▸ a1) (hn ▸ a2))).comp (f := fun x : ℝ => r x 1)
        cr.continuousAt).sub ((L2' _ (esc x) (nr l' n' x (hn' ▸ a3) (hn' ▸ a4))).comp (f :=
        fun x : ℝ => r x 1) cr.continuousAt)
  have arc₁ : ∀ x ∈ Ioo u v, ∀ y ∈ Ioo u v, D (r x 1) = D (r y 1) := fun x hx y hy => Ga.int_const
      isPreconnected_Ioo (f := fun x => D (r x 1))
    (fun x hx => (ct x hx.1.ne' (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        hx.2.ne (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)).continuousWithinAt)
        1 (fun x _ => eD _ (esc x)) hx hy
  have arc₂ : ∀ x ∈ Ioo v (u + 1), ∀ y ∈ Ioo v (u + 1), D (r x 1) = D (r y 1) := fun x hx y hy =>
      Ga.int_const isPreconnected_Ioo (f := fun x => D (r x 1))
    (fun x hx => (ct x (huv.trans hx.1).ne' (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        hx.1.ne' (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)).continuousWithinAt)
        1 (fun x _ => eD _ (esc x)) hx hy
  -- the jump at the ray `u`
  obtain ⟨Λ, q1, q2⟩ := L3 1 one_pos
  have hu1 : r u 1 = r (θ l) 1 := by rw [hn, E.add _ _ one_pos]
  rw [← hu1] at q1 q2
  have q3 : ContinuousAt L' (r u 1) := L2' _ (esc u) (nr l' n' u (hn' ▸ huv.ne)
      (by rw [← hn']; exact abs_lt.2 ⟨by linarith, by linarith⟩))
  have q4 := Ga.int_loc (q1.sub q3) (by
    filter_upwards [q2, (Ga.flw_cpt H (fl l)).isClosed.isOpen_compl.mem_nhds (esc u)]
        with z hz hz' using Ga.exp_diff (by rw [hz.1, L1' z hz']))
  obtain ⟨ε, hε, q5⟩ := Metric.mem_nhds_iff.1 (cr.continuousAt.preimage_mem_nhds (q2.and q4))
  obtain ⟨δ, δ0, δ1⟩ : ∃ δ, 0 < δ ∧ δ < min ε (min (1 / 2) (min (v - u) (u + 1 - v))) :=
      exists_between (by
    have := sub_pos.2 huv; have := sub_pos.2 hvu; positivity)
  obtain ⟨δ1, δ2⟩ := lt_min_iff.1 δ1
  obtain ⟨δ2, δ3⟩ := lt_min_iff.1 δ2
  obtain ⟨δ3, δ4⟩ := lt_min_iff.1 δ3
  obtain ⟨a1, a2⟩ := @q5 (u + δ) (by rw [mem_ball, Real.dist_eq,
      add_sub_cancel_left, abs_of_pos δ0]; exact δ1)
  obtain ⟨b1, b2⟩ := @q5 (u - δ) (by rw [mem_ball, Real.dist_eq,
      sub_sub_cancel_left, abs_neg, abs_of_pos δ0]; exact δ1)
  have a3 := a1.2.1 ⟨θ l + δ, 1, one_pos, ⟨by linarith, by linarith⟩, by beta_reduce; rw [hn,
      show θ l + n + δ = θ l + δ + n by ring, E.add _ _ one_pos]⟩
  have b3 := b1.2.2 (by
    rintro ⟨x, t, ht, ⟨x1, x2⟩, e⟩
    beta_reduce at e
    rw [hn, show θ l + n - δ = θ l - δ + n by ring, E.add _ _ one_pos] at e
    obtain ⟨-, k, hk⟩ := (E.inj _ _ _ _ one_pos ht).1 e
    have := Ga.noint (abs_lt.2 ⟨by linarith, by linarith⟩) hk
    rw [this] at hk; simp at hk; linarith)
  have hper : r (u - δ) 1 = r (u - δ + 1) 1 := by
    have := E.add (u - δ) 1 one_pos
    push_cast at this
    exact this.symm
  have c1 := arc₁ _ hm (u + δ) ⟨by linarith, by linarith⟩
  have c2 := arc₂ _ hm' (u - δ + 1) ⟨by linarith, by linarith⟩
  rw [← hper] at c2
  have : (d : ℂ) * (2 * π * I) = 0 := by
    simp only [hD, Pi.sub_apply] at c1 c2 key a2 b2 a3 b3
    linear_combination (-1 : ℂ) * a3 + b3 - a2 + b2 + c2 - c1 + key
  rcases mul_eq_zero.1 this with h | h
  · have : d = 0 := by exact_mod_cast h
    omega
  · exact Ga.pi_ne h
end

/-! ## Separation as in a tree -/
/-- strictly between -/
def Bt (x y : ℝ) : Set ℝ := Ioo (min x y) (max x y)
lemma bt_comm (x y : ℝ) : Bt x y = Bt y x := by rw [Bt, Bt, min_comm, max_comm]
lemma bt_near {x y s t : ℝ} (hs : s ∈ Bt x y) (ht : t ∈ Bt x s) :
    t ∈ Bt x y ∧ |t - x| < |s - x| :=
  by
  rcases le_total x y with h | h
  · rw [Bt, min_eq_left h, max_eq_right h] at hs ⊢
    rw [Bt, min_eq_left hs.1.le, max_eq_right hs.1.le] at ht
    rw [abs_of_pos (sub_pos.2 ht.1), abs_of_pos (sub_pos.2 hs.1)]
    exact ⟨⟨ht.1, ht.2.trans hs.2⟩, by linarith [ht.2]⟩
  · rw [Bt, min_eq_right h, max_eq_left h] at hs ⊢
    rw [Bt, min_eq_right hs.2.le, max_eq_left hs.2.le] at ht
    rw [abs_of_neg (sub_neg.2 ht.2), abs_of_neg (sub_neg.2 hs.2)]
    exact ⟨⟨hs.1.trans ht.1, ht.2⟩, by linarith [ht.1]⟩

/-- `SepA.trans` for given rays at `z` -/
lemma trans_ina {A B : Set ℝ} {y : ℂ} (hB : B.Nonempty) (h : SepA r y A B) {u' v' : ℝ}
    (k5 : InA (An r y) u' v') (k6 : InA B v' (u' + 1)) (k4 : v' < u' + 1) : InA A u' v' :=
  by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨m, a1, a2⟩ := k5 u h1
  obtain ⟨k, b1, b2⟩ := k5 v h2
  have h7 : k = m ∨ k = m - 1 :=
    by
    have c1 : (k : ℝ) < m + 1 := by linarith
    have c2 : (m : ℝ) - 2 < k := by linarith
    have c1 : k < m + 1 := by exact_mod_cast c1
    have c2 : m - 2 < k := by exact_mod_cast c2
    omega
  rcases h7 with rfl | rfl
  · exact (h5.shift k).mono a1.le b2.le
  · exfalso
    push_cast at b1 b2
    have :=
      (h6.shift (m - 1)).mono (u' := u') (v' := v') (by push_cast; linarith)
        (by push_cast; linarith)
    exact InA.not hB this k6

/-- `y` is not between `z` and `B` if `z` is between `y` and `B` -/
lemma ord {B : Set ℝ} {y z : ℂ} (hB : B.Nonempty) (h : SepA r y (An r z) B) :
    ¬SepA r z (An r y) B := fun h' => sep_ne_left (SepA.trans hB h' h) rfl

section
variable (N : Nest c r p q K a θ Z)
include N

lemma cusp_ang (i : Pt p q) : (An r (a (fl i))).Nonempty := ⟨_, N.land i⟩
lemma a_inj {i l : Pt p q} (e : a (fl i) = a (fl l)) : fl i = fl l := by
  obtain ⟨m, hm, n, hn⟩ := N.all (θ i) (fl l) (e ▸ N.land i)
  rw [N.ang_inj i m n hn, hm]
lemma cusp_fill (i : Pt p q) : a (fl i) ∈ fill c := N.sub i (N.mem i)

/--
two rays at the cusp of the first flower do not separate two centers that separate the flowers
-/
lemma uniq₁ {i j : Pt p q} (hij : fl i ≠ fl j) {z z' : ℂ}
    (h : SepA r z (An r (a (fl i))) (An r (a (fl j))))
    (h' : SepA r z' (An r (a (fl i))) (An r (a (fl j))))
    (hs : SepA r (a (fl i)) (An r z) (An r z')) : False :=
  by
  obtain ⟨g, X⟩ := N.dyn
  obtain ⟨u, v, u1, v1, huv, hvu, h3, h4⟩ := hs
  have hne : a (fl j) ≠ a (fl i) := fun e => hij (a_inj N e).symm
  have u1' : Ld r (u + 1) (a (fl i)) := by simpa using X.ld_add 1 u1
  rcases coh_an X (cusp_fill N j) (cusp_fill N i) hne u v u1 v1 huv hvu with h5 | h5
  · exact
      ord (cusp_ang N j)
        ⟨v, u + 1, v1, u1', hvu, by linarith, h4, by simpa using h5.shift 1⟩ h'
  · exact ord (cusp_ang N j) ⟨u, v, u1, v1, huv, hvu, h3, h5⟩ h

/-- **at most one center separates two flowers, if no third cusp does** -/
lemma uniq {i j : Pt p q} (hij : fl i ≠ fl j)
    (hno :
      ∀ l : Pt p q,
        fl i ≠ fl l → fl j ≠ fl l → ¬SepA r (a (fl l)) (An r (a (fl i))) (An r (a (fl j))))
    {z z' : ℂ} (hz : z ∈ Z) (hz' : z' ∈ Z)
    (h : SepA r z (An r (a (fl i))) (An r (a (fl j))))
    (h' : SepA r z' (An r (a (fl i))) (An r (a (fl j)))) : z' = z :=
  by
  obtain ⟨g, X⟩ := N.dyn
  have sy : ∀ {y A B}, SepA r y A B → SepA r y B A := fun h =>
    h.symm fun θ n y => X.ld_add n
  by_contra hne
  obtain ⟨j', hs⟩ := N.sepZ z hz z' hz' (Ne.symm hne)
  obtain ⟨l, rfl⟩ := Ga.fl_surj (p := p) (q := q) j'
  by_cases hi : fl i = fl l
  · exact uniq₁ N hij h h' (hi ▸ hs)
  by_cases hj : fl j = fl l
  · exact uniq₁ N hij.symm (sy h) (sy h') (hj ▸ hs)
  obtain ⟨u, v, u1, v1, huv, hvu, h3, h4⟩ := hs
  have u1' : Ld r (u + 1) (a (fl l)) := by simpa using X.ld_add 1 u1
  have ne : ∀ i', fl i' ≠ fl l → a (fl i') ≠ a (fl l) := fun i' h e => h (a_inj N e)
  rcases coh_an X (cusp_fill N i) (cusp_fill N l) (ne i hi) u v u1 v1 huv hvu with a1 |
      a1 <;>
    rcases coh_an X (cusp_fill N j) (cusp_fill N l) (ne j hj) u v u1 v1 huv hvu with b1 | b1
  · exact
      InA.not (cusp_ang N i) a1
        (trans_ina (cusp_ang N j) h' h4 (by simpa using b1.shift 1) (by linarith))
  · exact hno l hi hj ⟨u, v, u1, v1, huv, hvu, a1, b1⟩
  · exact hno l hi hj (sy ⟨u, v, u1, v1, huv, hvu, b1, a1⟩)
  · exact InA.not (cusp_ang N i) (trans_ina (cusp_ang N j) h h3 b1 hvu) a1

/-- **the only center that separates two flowers faces both** -/
lemma faces {i j : Pt p q} {z : ℂ} (hz : z ∈ Z) (h : SepA r z (An r (a (fl i))) (An r (a (fl j))))
    (hu : ∀ z' ∈ Z, SepA r z' (An r (a (fl i))) (An r (a (fl j))) → z' = z) : Adj r a θ Z z (fl i)
    := by
  classical
  obtain ⟨g, X⟩ := N.dyn
  have E := N.ex
  have sy : ∀ {y A B}, SepA r y A B → SepA r y B A := fun h => h.symm fun θ n y => X.ld_add n
  have cz : ∀ {z'} (l : Pt p q), z' ∈ Z → a (fl l) ≠ z' := fun l hz' e => N.z_off _ hz' l (e ▸
      N.mem l)
  have fin : ∀ x y : ℝ, {s | s ∈ Th r a Z ∧ s ∈ uIcc x y}.Finite := fun x y => Ga.th_fin N _ _
  -- a ray at `z` and a ray at the flower, with no such rays between
  obtain ⟨x, α, hx, hα, n1, n2⟩ : ∃ x α, Ld r x z ∧ Ld r α (a (fl i)) ∧ (∀ s ∈ Bt x α, ¬ Ld r s z)
      ∧ ∀ s ∈ Bt x α, ¬ Ld r s (a (fl i)) := by
    obtain ⟨u, v, u1, -⟩ := h
    obtain ⟨α, ⟨hα, hα'⟩, m1⟩ := exists_min_image {s | Ld r s (a (fl i)) ∧ s ∈ uIcc u (θ i)}
        (fun s => |s - u|) ((fin u (θ i)).subset fun s hs => ⟨Or.inl ⟨_, hs.1⟩, hs.2⟩) ⟨θ i,
        N.land i, right_mem_uIcc⟩
    obtain ⟨x, ⟨hx, hx'⟩, m2⟩ := exists_min_image {s | Ld r s z ∧ s ∈ uIcc α u} (fun s => |s - α|)
        ((fin α u).subset fun s hs => ⟨Or.inr ⟨z, hz, hs.1⟩, hs.2⟩) ⟨u, u1, right_mem_uIcc⟩
    have hxα : x ≠ α := fun e => cz i hz (tendsto_nhds_unique hα (e ▸ hx))
    refine ⟨x, α, hx, hα, fun s hs hs' => ?_, fun s hs hs' => ?_⟩
    · have h1 : s ∈ Bt α x := bt_comm x α ▸ hs
      rcases le_total α u with h2 | h2
      · rw [uIcc_of_le h2] at hx'
        rw [Bt, min_eq_left hx'.1, max_eq_right hx'.1] at h1
        have := m2 s ⟨hs', by rw [uIcc_of_le h2]; exact ⟨h1.1.le, h1.2.le.trans hx'.2⟩⟩
        simp only [abs_of_nonneg (sub_nonneg.2 hx'.1), abs_of_pos (sub_pos.2 h1.1)] at this
        linarith [h1.2]
      · rw [uIcc_of_ge h2] at hx'
        rw [Bt, min_eq_right hx'.2, max_eq_left hx'.2] at h1
        have := m2 s ⟨hs', by rw [uIcc_of_ge h2]; exact ⟨hx'.1.trans h1.1.le, h1.2.le⟩⟩
        simp only [abs_of_nonpos (sub_nonpos.2 hx'.2), abs_of_neg (sub_neg.2 h1.2)] at this
        linarith [h1.1]
    · have h1 : s ∈ Bt u α := by
        rcases le_total α u with h2 | h2
        · rw [uIcc_of_le h2] at hx'
          rw [Bt, min_eq_right hx'.1, max_eq_left hx'.1] at hs
          rw [Bt, min_eq_right h2, max_eq_left h2]; exact ⟨hs.1, hs.2.trans_le hx'.2⟩
        · rw [uIcc_of_ge h2] at hx'
          rw [Bt, min_eq_left hx'.2, max_eq_right hx'.2] at hs
          rw [Bt, min_eq_left h2, max_eq_right h2]; exact ⟨hx'.1.trans_lt hs.1, hs.2⟩
      have h3 : s ∈ uIcc u (θ i) ∧ |s - u| < |α - u| := by
        rcases le_total u (θ i) with h2 | h2
        · rw [uIcc_of_le h2] at hα' ⊢
          rw [Bt, min_eq_left hα'.1, max_eq_right hα'.1] at h1
          rw [abs_of_pos (sub_pos.2 h1.1), abs_of_nonneg (sub_nonneg.2 hα'.1)]
          exact ⟨⟨h1.1.le, h1.2.le.trans hα'.2⟩, by linarith [h1.2]⟩
        · rw [uIcc_of_ge h2] at hα' ⊢
          rw [Bt, min_eq_right hα'.2, max_eq_left hα'.2] at h1
          rw [abs_of_neg (sub_neg.2 h1.2), abs_of_nonpos (sub_nonpos.2 hα'.2)]
          exact ⟨⟨hα'.1.trans h1.1.le, h1.2.le⟩, by linarith [h1.1]⟩
      exact absurd (m1 s ⟨hs', h3.1⟩) (not_le.2 h3.2)
  obtain ⟨l, hl, n, rfl⟩ := N.all α _ hα
  refine ⟨x, l, hx, hl, n, fun s hs hs' => ?_⟩
  change s ∈ Bt x _ at hs'
  set α := θ l + n
  -- no center has a ray there
  have noZ : ∀ w ∈ Z, ∀ t ∈ Bt x α, ¬ Ld r t w := by
    by_contra! hcon
    obtain ⟨w₀, hw₀, t₀, ht₀, hl₀⟩ := hcon
    obtain ⟨t, ⟨⟨w, hw, htw⟩, ht⟩, m1⟩ := exists_min_image {t | (∃ w ∈ Z, Ld r t w) ∧ t ∈ Bt x α}
        (fun t => |t - x|) ((fin x α).subset fun s hs => ⟨Or.inr hs.1, Ioo_subset_Icc_self hs.2⟩)
        ⟨t₀, ⟨w₀, hw₀, hl₀⟩, ht₀⟩
    have hwz : z ≠ w := fun e => n1 t ht (e ▸ htw)
    obtain ⟨j', h1⟩ := N.sepZ z hz w hw hwz
    obtain ⟨l', rfl⟩ := Ga.fl_surj (p := p) (q := q) j'
    obtain ⟨b, hb, hb'⟩ := sep_btw E h1 (s := x) (t := t) hx htw
    obtain ⟨b1, b2⟩ := bt_near ht hb'
    have hli : fl l' ≠ fl i := fun e => n2 b b1 (e ▸ hb)
    obtain ⟨w', hw', u, v, u1, v1, huv, hvu, k1, k2⟩ := N.sepF _ _ hli
    have hzw : z ≠ w' := by
      rintro rfl
      obtain ⟨e, e1, e2⟩ := sep_btw E ⟨u, v, u1, v1, huv, hvu, k1, k2⟩ (s := b) (t := α) hb hα
      refine n1 e ?_ e1
      rw [bt_comm] at b1 ⊢
      exact (bt_near b1 (show e ∈ Bt α b by rw [bt_comm]; exact e2)).1
    rcases coh_an X (N.z_sub hz) (N.z_sub hw') hzw u v u1 v1 huv hvu with g1 | g1
    · rcases coh_an X (cusp_fill N j) (N.z_sub hw') (cz j hw') u v u1 v1 huv hvu with g2 | g2
      · exact hzw (hu w' hw' (sy ⟨u, v, u1, v1, huv, hvu, g2, k2⟩)).symm
      · exact InA.not (cusp_ang N i) (trans_ina (cusp_ang N j) h g1 g2 hvu) k2
    · obtain ⟨e, e1, e2⟩ := sep_btw E ⟨u, v, u1, v1, huv, hvu, k1, g1⟩ (s := b) (t := x) hb hx
      obtain ⟨e3, e4⟩ := bt_near b1 (show e ∈ Bt x b by rw [bt_comm]; exact e2)
      exact absurd (m1 e ⟨⟨w', hw', e1⟩, e3⟩) (not_le.2 (e4.trans b2))
  rcases hs with ⟨j', hs⟩ | ⟨w, hw, hs⟩
  · obtain ⟨l', rfl⟩ := Ga.fl_surj (p := p) (q := q) j'
    have hli : fl l' ≠ fl i := fun e => n2 s hs' (e ▸ hs)
    obtain ⟨w', hw', h1⟩ := N.sepF _ _ hli
    obtain ⟨e, e1, e2⟩ := sep_btw E h1 (s := s) (t := α) hs hα
    refine noZ w' hw' e ?_ e1
    rw [bt_comm] at hs' ⊢
    exact (bt_near hs' (show e ∈ Bt α s by rw [bt_comm]; exact e2)).1
  · exact noZ w hw s hs' hs

/--
**CoStar: an aligned class between two flowers has a center that faces both, exactly one.** It
separates the two flowers.
-/
theorem coStar' {σ : Cl p q} {γ : ℝ → ℂ} (h : InC r K a θ γ σ) (hσ : Okay σ)
    (hne : fl σ.k ≠ fl σ.k') :
    ∃ z ∈ Z,
      SepA r z (An r (a (fl σ.k))) (An r (a (fl σ.k'))) ∧
        Adj r a θ Z z (fl σ.k) ∧
          Adj r a θ Z z (fl σ.k') ∧
            ∀ z' ∈ Z, Adj r a θ Z z' (fl σ.k) → Adj r a θ Z z' (fl σ.k') → z' = z :=
  by
  obtain ⟨g, X⟩ := N.dyn
  have sy : ∀ {y A B}, SepA r y A B → SepA r y B A := fun h =>
    h.symm fun θ n y => X.ld_add n
  obtain ⟨z, hz, h1⟩ := N.sepF _ _ hne
  have hu : ∀ z' ∈ Z, SepA r z' (An r (a (fl σ.k))) (An r (a (fl σ.k'))) → z' = z :=
    fun z' hz' h' => uniq N hne (fun l h2 h3 => no_sep N h hσ h2 h3) hz hz' h1 h'
  refine
    ⟨z, hz, h1, faces N hz h1 hu, faces N hz (sy h1) fun z' hz' h' => hu z' hz' (sy h'),
      fun z' hz' h2 h3 => ?_⟩
  by_contra hzz
  obtain ⟨u, v, u1, v1, huv, hvu, h4, h5⟩ := h1
  rcases coh_an X (N.z_sub hz') (N.z_sub hz) hzz u v u1 v1 huv hvu with h6 | h6
  · exact adj_no N h3 hz ⟨u, v, u1, v1, huv, hvu, h6, h5⟩
  · exact adj_no N h2 hz (sy ⟨u, v, u1, v1, huv, hvu, h4, h6⟩)

/-- `CoStar` as in the blueprint -/
theorem coStar {σ : Cl p q} (h : ∃ γ, InC r K a θ γ σ) (hσ : Okay σ)
    (hne : fl σ.k ≠ fl σ.k') :
    ∃! z, z ∈ Z ∧ Adj r a θ Z z (fl σ.k) ∧ Adj r a θ Z z (fl σ.k') :=
  by
  obtain ⟨γ, h⟩ := h
  obtain ⟨z, h1, -, h2, h3, h4⟩ := coStar' N h hσ hne
  exact ⟨z, ⟨h1, h2, h3⟩, fun z' h => h4 z' h.1 h.2.1 h.2.2⟩
end
end MLC.Gr
