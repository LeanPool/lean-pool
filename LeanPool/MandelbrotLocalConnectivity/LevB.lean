/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LevA
public import LeanPool.MandelbrotLocalConnectivity.LitRenF

/-! # Renormalizations and their composition

`Dat R c n y U V N ψ β`: `f_c^n : U → V` is quadratic-like with connected filled Julia set `K`;
`ψ` conjugates it near `K` to `f_y`; `β ∈ K` corresponds to the landing point of the ray `0` of
`f_y`; and two of the sets
`f_c^i(K)`, `i < n`, meet at most in the images of `β`. Only the topology of `ψ` is used.
* `Dat.comp`: from such data for `(c, n, x)` and `(x, q, y)` data for `(c, n q, y)`;
* `Dat.renorm`: `Renorm c n`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Lev
open MLC.HC MLC.Lit MLC.LitRen
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/-- Topological quadratic-like straightening data with a marked landing point. -/
structure Dat (R : ℂ → ℝ → ℝ → ℂ) (c : ℂ) (n : ℕ) (y : ℂ) (U V N : Set ℂ) (ψ : ℂ → ℂ)
    (β : ℂ) : Prop where
  ql : TopQL c n U V
  zero : (0 : ℂ) ∈ Kf (f c)^[n] U
  conn : IsConnected (Kf (f c)^[n] U)
  opN : IsOpen N
  sub : Kf (f c)^[n] U ⊆ N
  cont : ContinuousOn ψ N
  inj : InjOn ψ N
  conj : ∀ z ∈ N, (f c)^[n] z ∈ N → ψ ((f c)^[n] z) = f y (ψ z)
  img : ψ '' Kf (f c)^[n] U = fill y
  mem : β ∈ Kf (f c)^[n] U
  fix : (f c)^[n] β = β
  land : Lands R y 0 (ψ β)
  rule :
    ∀ i < n,
      ∀ j < n,
        i ≠ j →
          ∀ z ∈ (f c)^[i] '' Kf (f c)^[n] U ∩ (f c)^[j] '' Kf (f c)^[n] U,
            z = (f c)^[i] β ∧ z = (f c)^[j] β

variable {R : ℂ → ℝ → ℝ → ℂ} {c x y : ℂ} {n q : ℕ} {U V N U' V' N₂ : Set ℂ} {ψ φ : ℂ → ℂ} {β β' : ℂ}

/-- such a map is simply renormalizable -/
theorem Dat.renorm (D : Dat R c n y U V N ψ β) (hRM : Ident.RiemannMapping) (hn : 1 < n)
    (hb : ∀ b, Lands R y 0 b → IsConnected (fill y \ { b })) : MLC.Renorm c n :=
  by
  have hK := K_compact hRM (by omega) D.ql
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := D.ql
  exact
    ⟨hn, U, V, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, D.conn, D.mem, D.fix,
      conn_pull hK (D.cont.mono D.sub) (D.inj.mono D.sub)
        (by change IsConnected (ψ '' Kf (f c)^[n] U \ {ψ β}); rw [D.img]; exact hb _ D.land)
        D.mem,
      fun i k h1 h2 z hz => D.rule i (h1.trans h2) k h2 h1.ne z hz⟩

lemma it_add (a b : ℕ) (z : ℂ) : ((f c)^[a]) ((f c)^[b] z) = (f c)^[a + b] z :=
  (Function.iterate_add_apply _ _ _ _).symm

/-- **The touching rule for the composition.** `K = K_A ∩ ψ⁻¹(K_B)`. -/
theorem rule_comp (hRM : Ident.RiemannMapping) (hn : 0 < n) (hq : 2 ≤ q) (A : Dat R c n x U V N ψ
    β) (B : Dat R x q y U' V' N₂ φ β') {W W' : Set ℂ} {γ : ℂ} (hW : TopQL c (n * q) W W')
    (hKA : Kf (f c)^[n * q] W ⊆ Kf (f c)^[n] U) (hKB : MapsTo ψ (Kf (f c)^[n * q] W) (Kf (f x)^[q]
        U')) (hγ : γ ∈ Kf (f c)^[n * q] W) (hγβ : ψ γ = β') :
    ∀ i < n * q, ∀ j < n * q, i ≠ j → ∀ z ∈ (f c)^[i] '' Kf (f c)^[n * q] W ∩ (f c)^[j]
        '' Kf (f c)^[n * q] W, z = (f c)^[i] γ ∧ z = (f c)^[j] γ := by
  have hp : 0 < n * q := Nat.mul_pos hn (by omega)
  set K := Kf (f c)^[n * q] W
  set g := (f c)^[n] with hg
  have hAm : ∀ a, ∀ z ∈ Kf g U, g^[a] z ∈ Kf g U := fun a z hz k => by
    rw [← Function.iterate_add_apply]; exact hz _
  have hψg : ∀ a, ∀ z ∈ Kf g U, ψ (g^[a] z) = (f x)^[a] (ψ z) := fun a z hz => by
    induction a with
    | zero => rfl
    | succ a ih =>
      have h := hAm (a + 1) z hz
      rw [Function.iterate_succ_apply'] at h
      rw [Function.iterate_succ_apply', A.conj _ (A.sub (hAm a z hz)) (A.sub h), ih,
          Function.iterate_succ_apply']
  have hga : ∀ a z, g^[a] z = (f c)^[n * a] z := fun a z => by rw [hg, ← Function.iterate_mul]
  have hfix : (f x)^[q] β' = β' := B.fix
  have hsurj : ∀ v ∈ Kf (f x)^[q] U', ∃ u ∈ Kf (f x)^[q] U', (f x)^[q] u = v := fun v hv => K_surj
      hRM (by omega) B.ql hv
  -- in `f_x`, with the indices `0, …, q`
  have ruleB : ∀ a b, a < b → b ≤ q → (a, b) ≠ (0, q) → ∀ u ∈ Kf (f x)^[q] U', ∀ v ∈ Kf (f x)^[q]
      U', (f x)^[a] u = (f x)^[b] v → (f x)^[a] u = (f x)^[a] β' ∧ (f x)^[a] u = (f x)^[b] β' := by
    intro a b hab hb hne u hu v hv h
    rcases hb.lt_or_eq with h1 | rfl
    · exact B.rule a (hab.trans h1) b h1 hab.ne _ ⟨⟨u, hu, rfl⟩, v, hv, h.symm⟩
    · have ha : a ≠ 0 := fun h => hne (by rw [h])
      have h2 := B.rule a hab 0 (by omega) ha _ ⟨⟨u, hu, rfl⟩, (f x)^[b] v, Kf_maps hv, h.symm⟩
      exact ⟨h2.1, h2.2.trans hfix.symm⟩
  -- the same residue
  have same : ∀ a b, a < b → b ≤ q → (a, b) ≠ (0, q) → ∀ u ∈ K, ∀ v ∈ K, (f c)^[n * a] u =
      (f c)^[n * b] v → (f c)^[n * a] u = (f c)^[n * a] γ ∧ (f c)^[n * a] u = (f c)^[n * b] γ := by
    intro a b hab hb hne u hu v hv h
    rw [← hga, ← hga] at h
    have h1 := congrArg ψ h
    rw [hψg _ _ (hKA hu), hψg _ _ (hKA hv)] at h1
    obtain ⟨h2, h3⟩ := ruleB a b hab hb hne _ (hKB hu) _ (hKB hv) h1
    rw [← hγβ, ← hψg _ _ (hKA hu), ← hψg _ _ (hKA hγ)] at h2 h3
    rw [← hga, ← hga, ← hga]
    exact ⟨A.inj (A.sub (hAm _ _ (hKA hu))) (A.sub (hAm _ _ (hKA hγ))) h2, A.inj (A.sub (hAm _ _
        (hKA hu))) (A.sub (hAm _ _ (hKA hγ))) h3⟩
  have hγp : (f c)^[n * q] γ = γ := by
    rw [← hga]
    refine A.inj (A.sub (hAm _ _ (hKA hγ))) (A.sub (hKA hγ)) ?_
    rw [hψg _ _ (hKA hγ), hγβ, hfix]
  -- a point of `f^i(K)` is determined by its last image in `K`
  have pull : ∀ i, 1 ≤ i → i < n * q → ∀ u ∈ K, ∀ k, k ≤ n * q - i → (f c)^[k] ((f c)^[i] u) =
      (f c)^[k] ((f c)^[i] γ) → (f c)^[i] u = (f c)^[i] γ := by
    intro i h1 h2 u hu k hk h
    refine inj_i hp hW h1 h2.le ⟨u, hu, rfl⟩ ⟨γ, hγ, rfl⟩ ?_
    have h3 := congrArg (f c)^[n * q - i - k] h
    rwa [it_add (n * q - i - k) k, it_add (n * q - i - k) k, Nat.sub_add_cancel hk] at h3
  -- one index at a time
  have one : ∀ i < n * q, ∀ j < n * q, i ≠ j → ∀ u ∈ K, ∀ v ∈ K, (f c)^[i] u = (f c)^[j]
      v → (f c)^[i] u = (f c)^[i] γ := by
    intro i hi j hj hij u hu v hv h
    have di := Nat.div_add_mod i n; have dj := Nat.div_add_mod j n
    have ri := Nat.mod_lt i hn; have rj := Nat.mod_lt j hn
    have qi : i / n < q := Nat.div_lt_of_lt_mul hi
    have qj : j / n < q := Nat.div_lt_of_lt_mul hj
    by_cases hr : i % n = j % n
    · -- the same residue
      have hab : i / n ≠ j / n := fun e => hij (by rw [← di, ← dj, hr, e])
      have key : ∀ a b, a ≠ b → a ≤ q → b ≤ q → (a, b) ≠ (0, q) → (b, a) ≠ (0, q) → (f c)^[n * a]
          u = (f c)^[n * b] v → (f c)^[n * a] u = (f c)^[n * a] γ := fun a b h1 h2 h3 h4 h5 h6 => by
        rcases lt_or_gt_of_ne h1 with h7 | h7
        · exact (same a b h7 h3 h4 u hu v hv h6).1
        · exact h6.trans (same b a h7 h2 h5 v hv u hu h6.symm).2
      by_cases h0 : i % n = 0
      · have ei : i = n * (i / n) := by omega
        have ej : j = n * (j / n) := by omega
        rw [ei]
        refine key _ _ hab qi.le qj.le (fun e => ?_) (fun e => ?_) ?_
        · have he := congrArg Prod.snd e
          simp only at he
          omega
        · have he := congrArg Prod.snd e
          simp only at he
          omega
        · rw [← ei, ← ej]
          exact h
      · have ei : n - i % n + i = n * (i / n + 1) := by rw [Nat.mul_succ]; omega
        have ej : n - i % n + j = n * (j / n + 1) := by rw [Nat.mul_succ]; omega
        have hle : n * (i / n + 1) ≤ n * q := Nat.mul_le_mul_left n qi
        refine pull i (Nat.pos_of_ne_zero fun h => h0 (by rw [h, Nat.zero_mod])) hi u hu (n - i %
            n) (by omega) ?_
        rw [it_add, it_add, ei]
        refine key _ (j / n + 1) (by omega) qi qj (fun e => by have := congrArg Prod.fst e; simp
            at this) (fun e => by have := congrArg Prod.fst e; simp at this) ?_
        rw [← ei, ← ej, ← it_add, ← it_add, h]
    · -- different residues: the point is `f^r(β_A)`, fixed by `f^n`
      have hs : ∀ i, (f c)^[i] = fun w => (f c)^[i % n] (g^[i / n] w) := fun i => by
        funext w; rw [hga, it_add, Nat.add_comm, Nat.div_add_mod]
      have h1 := (A.rule _ ri _ rj hr ((f c)^[i] u) ⟨⟨_, hAm (i / n) _ (hKA hu), (congrFun (hs i)
          u).symm⟩, _, hAm (j / n) _ (hKA hv), by rw [h]; exact (congrFun (hs j) v).symm⟩).1
      have h2 : (f c)^[n] ((f c)^[i] u) = (f c)^[i] u := by
        rw [h1, it_add, Nat.add_comm, ← it_add]; exact congrArg _ A.fix
      have h3 : ∀ w ∈ K, (f c)^[n] w = w → w = γ := fun w hw hwn => by
        have he := same 0 1 one_pos (by omega) (fun e => by
          have he := congrArg Prod.snd e
          simp only at he
          omega) w hw w hw (by rw [mul_zero, mul_one, hwn]; rfl)
        simpa using he.1
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact h3 u hu h2
      · refine pull i hi0 hi u hu _ le_rfl ?_
        rw [split_iter hi.le, split_iter hi.le, hγp]
        refine h3 _ (Kf_maps hu) ?_
        rw [← split_iter hi.le u, it_add, Nat.add_comm, ← it_add, h2]
  rintro i hi j hj hij z ⟨⟨u, hu, rfl⟩, v, hv, h⟩
  exact ⟨one i hi j hj hij u hu v hv h.symm, h.symm.trans (one j hj i hi hij.symm v hv u hu h)⟩

/-- **Composition.** -/
theorem Dat.comp (hRM : Ident.RiemannMapping) (hn : 0 < n) (hq : 2 ≤ q) (A : Dat R c n x U V N ψ
    β) (B : Dat R x q y U' V' N₂ φ β') :
    ∃ W W' N₃ γ, Dat R c (n * q) y W W' N₃ (φ ∘ ψ) γ := by
  have hq0 : 0 < q := by omega
  set g := (f c)^[n] with hg
  have hgc : Continuous g := (Pseudo.f_iter_diff c n).continuous
  -- the neighbourhood on which `q` steps are conjugated
  set N' : Set ℂ := ⋂ j ∈ Finset.range (q + 1), g^[j] ⁻¹' (N ∩ U) with hN'
  have mN : ∀ z, z ∈ N' ↔ ∀ j ≤ q, g^[j] z ∈ N ∩ U := fun z => by simp only [hN', mem_iInter,
      Finset.mem_range, Nat.lt_succ_iff, mem_preimage]
  have hNo : IsOpen N' := isOpen_biInter_finset fun j _ => (A.opN.inter A.ql.1).preimage
      (hgc.iterate j)
  have hAm : ∀ a, ∀ z ∈ Kf g U, g^[a] z ∈ Kf g U := fun a z hz k => by
    rw [← Function.iterate_add_apply]; exact hz _
  have hKN : Kf g U ⊆ N' := fun z hz => (mN z).2 fun j _ => ⟨A.sub (hAm j z hz), hz j⟩
  have hNN : N' ⊆ N := fun z hz => ((mN z).1 hz 0 (Nat.zero_le _)).1
  have hc := A.cont.mono hNN
  have hj : ∀ z ∈ N', ∀ j ≤ q, g^[j] z ∈ N ∧ ψ (g^[j] z) = (f x)^[j] (ψ z) := fun z hz j => by
    induction j with
    | zero => exact fun _ => ⟨hNN hz, rfl⟩
    | succ j ih =>
      intro h
      have h1 := ((mN z).1 hz (j + 1) h).1
      refine ⟨h1, ?_⟩
      have h2 := ih (by omega)
      rw [Function.iterate_succ_apply'] at h1 ⊢
      rw [A.conj _ h2.1 h1, h2.2, Function.iterate_succ_apply']
  have h0 : (0 : ℂ) ∈ N' := hKN A.zero
  have hz : ψ 0 = 0 := crit_zero (g := g) (N := N') (y := x) (hNo.mem_nhds h0) (hc.continuousAt
      (hNo.mem_nhds h0)) (A.inj.mono hNN) (fun z => Pseudo.f_iter_even c z hn)
    fun z hz => (hj z hz 1 (by omega)).2
  -- shrink the second restriction
  have hO : IsOpen (ψ '' N') := IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      hNo hc (A.inj.mono hNN) rfl
  have hBf : Kf (f x)^[q] U' ⊆ ψ '' Kf g U := by rw [A.img]; exact K_fill hq0 B.ql
  obtain ⟨E, V₁, e1, e2, e3⟩ := (ql_of_top hRM hq0 B.ql).deep B.zero hO (hBf.trans (image_mono hKN))
  have hE := subset_closure.trans e2
  have e4 := e1.pull (e3 (Kf_maps B.zero))
  have hKE : Kf (f x)^[q] (E ∩ (f x)^[q] ⁻¹' E) = Kf (f x)^[q] U' := by
    ext w; constructor
    · exact fun h k => (hE (h k).1).2
    · intro h k
      have h1 : ∀ k, ((f x)^[q])^[k] w ∈ E := fun k => e3 fun i => by
        rw [← Function.iterate_add_apply]; exact h _
      exact ⟨h1 k, by rw [mem_preimage, ← Function.iterate_succ_apply' (f :=
          (f x)^[q])]; exact h1 (k + 1)⟩
  obtain ⟨hW, hK⟩ := pull_top (c := c) (x := x) (n := n) (q := q) hNo h0 hNN hc A.inj hz hj (fun z
      hz j hj h => A.ql.2.2.2.2.2.2.2.2.2.1 _ ((mN z).1 hz j hj.le).2 h) (topQL e4)
      (hE.trans inter_subset_left)
  rw [hKE] at hK
  set W := N' ∩ ψ ⁻¹' (E ∩ (f x)^[q] ⁻¹' E)
  have hKA : Kf (f c)^[n * q] W ⊆ Kf g U := by
    rw [hK]; rintro z ⟨h1, h2⟩
    obtain ⟨w, hw, h3⟩ := hBf h2
    rw [← A.inj (A.sub hw) (hNN h1) h3]; exact hw
  have hKB : MapsTo ψ (Kf (f c)^[n * q] W) (Kf (f x)^[q] U') := by rw [hK]; exact fun z hz => hz.2
  have hKi : ψ '' Kf (f c)^[n * q] W = Kf (f x)^[q] U' := by
    refine Subset.antisymm hKB.image_subset fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := hBf hw
    exact ⟨z, by rw [hK]; exact ⟨hKN hz, hw⟩, rfl⟩
  obtain ⟨γ, hγ, hγβ⟩ : β' ∈ ψ '' Kf (f c)^[n * q] W := hKi ▸ B.mem
  have hit : (f c)^[n * q] = g^[q] := Function.iterate_mul _ _ _
  have hKe : Kf (f c)^[n * q] W = (Function.invFunOn ψ (Kf g U)) '' Kf (f x)^[q] U' := by
    rw [← hKi, image_image]
    ext z; constructor
    · intro hz; exact ⟨z, hz, (A.inj.mono A.sub).leftInvOn_invFunOn (hKA hz)⟩
    · rintro ⟨w, hw, rfl⟩
      have h := (A.inj.mono A.sub).leftInvOn_invFunOn (hKA hw)
      change Function.invFunOn ψ (Kf (f c)^[n] U) (ψ w) ∈ _
      rw [h]; exact hw
  have hsc : ContinuousOn (Function.invFunOn ψ (Kf g U)) (ψ '' Kf g U) := by
    have hKc := K_compact hRM hn A.ql
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨ψ '' (Kf g U ∩ C), ((hKc.inter_right hC).image_of_continuousOn (A.cont.mono
        (inter_subset_left.trans A.sub))).isClosed, ?_⟩
    have hl := (A.inj.mono A.sub).leftInvOn_invFunOn
    ext w; constructor
    · rintro ⟨h1, z, hz, rfl⟩
      rw [mem_preimage, hl hz] at h1
      exact ⟨⟨z, ⟨hz, h1⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, h1⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hl hz]; exact h1, z, hz, rfl⟩
  refine ⟨W, _, N' ∩ ψ ⁻¹' N₂, γ, hW, ?_, ?_, hc.isOpen_inter_preimage hNo B.opN, ?_, ?_, ?_, ?_,
      ?_, hγ, ?_, ?_, rule_comp hRM hn hq A B hW hKA hKB hγ hγβ⟩
  · rw [hK]; exact ⟨h0, by rw [mem_preimage, hz]; exact B.zero⟩
  · rw [hKe]; exact B.conn.image _ (hsc.mono hBf)
  · exact fun z hz => ⟨hKN (hKA hz), B.sub (hKB hz)⟩
  · exact B.cont.comp (hc.mono inter_subset_left) fun z hz => hz.2
  · exact fun z hz w hw h => A.inj (hNN hz.1) (hNN hw.1) (B.inj hz.2 hw.2 h)
  · rintro z hz hz'
    have h1 := (hj z hz.1 q le_rfl).2
    have h2 : (f x)^[q] (ψ z) ∈ N₂ := by rw [← h1, ← hit]; exact hz'.2
    change φ (ψ ((f c)^[n * q] z)) = f y (φ (ψ z))
    rw [hit, h1, B.conj _ hz.2 h2]
  · rw [image_comp, hKi, B.img]
  · rw [hit]
    refine A.inj (A.sub (hAm _ _ (hKA hγ))) (A.sub (hKA hγ)) ?_
    rw [(hj γ (hKN (hKA hγ)) q le_rfl).2, hγβ, B.fix]
  · change Lands R y 0 (φ (ψ γ)); rw [hγβ]; exact B.land

end MLC.Lev
