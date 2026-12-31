/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitB
public import LeanPool.MandelbrotLocalConnectivity.TopCopy
public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB

/-!
# Complex conjugation permutes the prime copies (`ConjFact`)

`conjFact`: complex conjugation carries a prime small copy to a prime small copy of the same
period and commutes with the tuning maps. [Jas26b, 14.1] uses this without citation. PROVED from
`LitRen`, `LevelCite`, `StrUnique`, `McM71`, `TuningClassP`, `SatTuning`, `Mil00b.limb` (all
ACCEPTED).
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Lit
open MLC.HC MLC.Prim MLC.Primitive MLC.ParamFacts MLC.PrimCopy MLC.Crossing

local notation "σ" => (starRingEnd ℂ : ℂ → ℂ)

variable {T : TuningData} {𝒦 : List T.P → M → Set ℂ} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ}

lemma wp_one (i : T.P) : T.wordPeriod [i] = T.period i := by simp [TuningData.wordPeriod]

lemma wp_cons (i : T.P) (v : List T.P) :
    T.wordPeriod (i :: v) = T.period i * T.wordPeriod v := by simp [TuningData.wordPeriod]

lemma wp_pos (v : List T.P) : 1 ≤ T.wordPeriod v := T.one_le_wordPeriod v

/-- as `ren_copy`, with the root of an attached copy excluded -/
lemma ren_copy' (L : LitRen T) {c : ℂ} {p : ℕ} (h : Renorm c p) :
    ∃ (u : List T.P) (y : M),
      u ≠ [] ∧
        (Attached T u → (y : ℂ) ≠ 1 / 4) ∧
          T.wordPeriod u = p ∧ ((T.comp u y : M) : ℂ) = c :=
  by
  rcases types h with h | h
  · obtain ⟨u, y, h1, h0, h2, h3⟩ := L.disj c p h;
    exact ⟨u, y, h1, fun h => absurd h h0, h2, h3⟩
  · obtain ⟨u, y, h1, -, h0, h2, h3⟩ := L.beta c p h; exact ⟨u, y, h1, fun _ => h0, h2, h3⟩

/--
a word that is a period of a copy containing a point of the prime copy `i` is at least `T.period
i`, with equality only for `[i]`
-/
lemma word_of_mem {i : T.P} {x y : M} {u : List T.P} (hu : u ≠ [])
    (h : T.comp u y = T.τ i x) (hp : T.wordPeriod u ≤ T.period i) : u = [i] :=
  by
  obtain ⟨j, v, rfl⟩ := List.exists_cons_of_ne_nil hu
  have hij : j = i := by
    by_contra hne
    exact disjoint_left.1 (T.disj j i hne) ⟨T.comp v y, h⟩ ⟨x, rfl⟩
  subst hij
  rw [wp_cons] at hp
  have h0 : 0 < T.period j := by have := T.two_le_period j; omega
  have h1 : T.wordPeriod v ≤ 1 := by
    by_contra hv; push Not at hv
    have := Nat.mul_le_mul_left (T.period j) hv
    nlinarith
  rcases v with _ | ⟨k, v⟩
  · rfl
  · rw [wp_cons] at h1
    have a := T.two_le_period k; have b := wp_pos (T := T) v
    nlinarith

/--
a quadratic-like restriction of `f_c^p` of class `x` at the point `c = τ_i(x)` of a prime copy,
off the root of a satellite one
-/
lemma class_letter (hT : TuningClassP T 𝒦) (S : SatTuning T rot R)
    (hna : ∀ i, ¬T.satellite i → ¬Attached T [i]) (i : T.P) (x : M)
    (hx : T.satellite i → (x : ℂ) ≠ 1 / 4) :
    ∃ E V, QL (f (T.τ i x : M))^[T.period i] E V ∧ Cls x (f (T.τ i x : M))^[T.period i] E :=
  by
  by_cases hi : T.satellite i
  · obtain ⟨U', U, ψ, β, h1, h2, h3, h4, -⟩ := (S.simple i hi).ren x (hx hi)
    exact ⟨U', U, h1, h2, h3, Fib.hyb_iff.2 ⟨ψ, h4⟩⟩
  · obtain ⟨E, V, h1, h2, -⟩ := hT [] i (hna i hi) x
    have e1 : per T [] i = T.period i := by simp [per, TuningData.wordPeriod]
    have e2 : pt T [] i x = (T.τ i x : M) := by simp [pt, TuningData.comp]
    rw [e1, e2] at h1 h2
    exact ⟨E, V, h1, h2⟩

/-- **the conjugate of a point of a prime copy**, off the root -/
theorem conj_point (L : LitRen T) (hL : LevelCite T) (hU : StrUnique) (M71 : McM71)
    (hT : TuningClassP T 𝒦) (S : SatTuning T rot R)
    (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (hna : ∀ i, ¬T.satellite i → ¬Attached T [i])
    (hat : ∀ i, T.satellite i → Attached T [i]) (i : T.P) (x : M) (hx : (x : ℂ) ≠ 1 / 4) :
    ∃ j, T.period j = T.period i ∧ T.τ j (conjM x) = conjM (T.τ i x) :=
  by
  have h1 : Renorm (T.τ i x : M) (T.period i) := by
    have := hL [i] x (by simp) hx; rwa [wp_one] at this
  have h2 : Renorm (conjM (T.τ i x) : M) (T.period i) := renorm_conj h1
  obtain ⟨u, y, hu, hy, hp, hc⟩ := ren_copy' L h2
  have hc' : T.comp u y = conjM (T.τ i x) := Subtype.ext hc
  obtain ⟨j, v, rfl⟩ := List.exists_cons_of_ne_nil hu
  have hv : v = [] := by
    by_contra hv
    obtain ⟨k, v', rfl⟩ := List.exists_cons_of_ne_nil hv
    have h3 : Renorm (T.τ j (T.comp (k :: v') y) : M) (T.period j) := by
      have := hL [j] (T.comp (k :: v') y) (by simp) (hq k _); rwa [wp_one] at this
    have h4 : Renorm (T.τ i x : M) (T.period j) :=
      by
      have := renorm_conj h3
      rw [show T.τ j (T.comp (k :: v') y) = conjM (T.τ i x) from hc'] at this
      rwa [show σ (conjM (T.τ i x) : M) = (T.τ i x : M) from ss _] at this
    obtain ⟨u', y', hu', -, hp', hc2⟩ := ren_copy' L h4
    rw [wp_cons, wp_cons] at hp
    have a := T.two_le_period k; have b := wp_pos (T := T) v'; have d := T.two_le_period j
    have hlt : T.period j < T.period i := by rw [← hp]; nlinarith [Nat.mul_le_mul a b]
    have := word_of_mem hu' (Subtype.ext hc2) (by omega)
    rw [this, wp_one] at hp'
    omega
  subst hv
  rw [wp_one] at hp
  have hc3 : T.τ j y = conjM (T.τ i x) := hc'
  refine ⟨j, hp, ?_⟩
  obtain ⟨E, V, k1, k2⟩ := class_letter hT S hna i x fun _ => hx
  obtain ⟨E', V', k3, k4⟩ := class_letter hT S hna j y fun h => hy (hat j h)
  rw [hp, hc3] at k3 k4
  have e : conjM x = y :=
    cls_unique M71 hU (by have := T.two_le_period i; omega) (QL_conj k1) k3 (cls_conj k2) k4
  rw [e, hc3]

lemma Zpoly_ne {p : ℕ} (hp : 1 ≤ p) : Zpoly p ≠ 0 := fun h => by
  have h1 : ∀ c, (f c)^[p] 0 = 0 := fun c => by rw [← eval_Zpoly, h, Polynomial.eval_zero]
  have h2 : ∀ n : ℕ, (2 : ℝ) ≤ ‖(f 2)^[n + 1] 0‖ := fun n => by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h3 := norm_sub_le (((f 2)^[n + 1] 0) ^ 2 + 2) (2 : ℂ)
      rw [add_sub_cancel_right] at h3
      rw [norm_pow] at h3
      have h4 : ‖(2 : ℂ)‖ = 2 := by simp
      change 2 ≤ ‖((f 2)^[n + 1] 0) ^ 2 + 2‖
      nlinarith
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have := h2 n; rw [h1] at this; norm_num at this

/--
there are finitely many prime copies of a given period: their centers are zeros of a polynomial
-/
lemma finite_period (F : SizeFacts T) {p : ℕ} (hp : 1 ≤ p) :
    {j : T.P | T.period j = p}.Finite :=
  by
  refine
    Set.Finite.of_finite_image (f := fun j => T.center [j])
      (((Zpoly p).roots.toFinset.finite_toSet).subset ?_) fun i _ j _ e => ?_
  · rintro _ ⟨j, hj, rfl⟩
    have h := F.center_per [j]
    rw [wp_one, show T.period j = p from hj] at h
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Zpoly_ne hp),
      Polynomial.IsRoot.def, eval_Zpoly]
    exact h
  · by_contra hne
    exact disjoint_left.1 (T.disj i j hne) ⟨_, rfl⟩ ⟨_, (Subtype.val_injective e).symm⟩

lemma continuous_conjM : Continuous conjM :=
  (Complex.continuous_conj.comp continuous_subtypeVal).subtype_mk _

lemma quarter_mem_closure (T : TuningData) :
    (⟨1 / 4, quarter_mem_M⟩ : M) ∈ closure {x : M | (x : ℂ) ≠ 1 / 4} :=
  by
  rw [closure_subtype]
  refine closure_mono (fun z hz => ?_) quarter_closure
  exact
    ⟨⟨z, card_sub T hz⟩, fun h =>
      quarter_notMem_Card (by rw [← show z = 1 / 4 from h]; exact hz), rfl⟩

/--
**the letter does not depend on the point**: `M ∖ {1/4}` is connected, and the prime copies of
period `p` are finitely many disjoint closed sets
-/
theorem conj_letter (F : SizeFacts T) (hlimb : IsPreconnected (M \ {(1 : ℂ) / 4})) (i : T.P)
    (h :
      ∀ x : M,
        (x : ℂ) ≠ 1 / 4 →
          ∃ j, T.period j = T.period i ∧ T.τ j (conjM x) = conjM (T.τ i x)) :
    ∃ j, T.period j = T.period i ∧ ∀ x, T.τ j (conjM x) = conjM (T.τ i x) :=
  by
  have hz : ((⟨0, zero_mem_M⟩ : M) : ℂ) ≠ 1 / 4 := by norm_num
  obtain ⟨j, hj, h0⟩ := h _ hz
  let A : T.P → Set M := fun k => {x | T.τ k (conjM x) = conjM (T.τ i x)}
  have hA : ∀ k, IsClosed (A k) := fun k =>
    isClosed_eq ((T.cont k).comp continuous_conjM) (continuous_conjM.comp (T.cont i))
  have hdis : ∀ k k' x, x ∈ A k → x ∈ A k' → k = k' := fun k k' x h1 h2 =>
    by
    by_contra hne
    exact disjoint_left.1 (T.disj k k' hne) ⟨_, rfl⟩ ⟨_, (Eq.trans h1 (Eq.symm h2)).symm⟩
  let B : Set M := ⋃ k ∈ {k | T.period k = T.period i} \ { j }, A k
  have hB : IsClosed B :=
    ((finite_period F (by have := T.two_le_period i; omega)).subset
          sdiff_subset).isClosed_biUnion
      fun k _ => hA k
  have hce : IsClosedEmbedding (Subtype.val : M → ℂ) :=
    isClosed_M.isClosedEmbedding_subtypeVal
  have hall : ∀ x : M, (x : ℂ) ≠ 1 / 4 → x ∈ A j :=
    by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hxj⟩ := hcon
    obtain ⟨k, hk, hkx⟩ := h x hx
    have hcov : M \ {(1 : ℂ) / 4} ⊆ Subtype.val '' A j ∪ Subtype.val '' B := fun z hz =>
      by
      obtain ⟨k, hk, hkz⟩ := h ⟨z, hz.1⟩ hz.2
      by_cases e : k = j
      · exact Or.inl ⟨_, by subst e; exact hkz, rfl⟩
      · exact Or.inr ⟨⟨z, hz.1⟩, mem_biUnion (show k ∈ _ from ⟨hk, e⟩) hkz, rfl⟩
    obtain ⟨z, -, ⟨a, ha, ha'⟩, b, hb, hb'⟩ :=
      isPreconnected_closed_iff.1 hlimb _ _ (hce.isClosedMap _ (hA j))
        (hce.isClosedMap _ hB) hcov ⟨0, ⟨zero_mem_M, hz⟩, ⟨_, h0, rfl⟩⟩
        ⟨x, ⟨x.property, hx⟩, x,
          mem_biUnion
            (show k ∈ _ from ⟨hk, fun e => hxj (by rw [← show k = j from e]; exact hkx)⟩)
            hkx,
          rfl⟩
    have e : a = b := Subtype.ext (ha'.trans hb'.symm)
    subst e
    obtain ⟨k', hk', h5⟩ := mem_iUnion₂.1 hb
    exact hk'.2 (hdis _ _ _ h5 ha)
  refine ⟨j, hj, fun x => ?_⟩
  by_cases hx : (x : ℂ) = 1 / 4
  · have :=
      closure_minimal (show {x : M | (x : ℂ) ≠ 1 / 4} ⊆ A j from hall) (hA j)
        (quarter_mem_closure T)
    rwa [show x = ⟨1 / 4, quarter_mem_M⟩ from Subtype.ext hx]
  · exact hall x hx

lemma e_eq {s t : ℝ} (h : Chart.e s = Chart.e t) : ∃ n : ℤ, s = t + n := by
  unfold Chart.e at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have : (s : ℂ) = t + n := mul_left_cancel₀ h2 (by rw [hn]; ring)
  exact_mod_cast this

lemma conj_e (t : ℝ) : σ (Chart.e t) = Chart.e (-t) := by
  unfold Chart.e
  rw [← Complex.exp_conj]; congr 1
  simp [Complex.conj_ofNat]

/-- **`ConjFact`** -/
theorem conjFact (L : LitRen T) (hL : LevelCite T) (hU : StrUnique) (M71 : McM71)
    (hT : TuningClassP T 𝒦) (S : SatTuning T rot R) (SP : SmallP T 𝒦) (F : SizeFacts T)
    (hlimb : IsPreconnected (M \ {(1 : ℂ) / 4}))
    (hhalf : ∀ i, T.satellite i → |rot i| ≤ 1 / 2)
    (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (hna : ∀ i, ¬ T.satellite i → ¬ Attached T [i])
        (hat : ∀ i, T.satellite i → Attached T [i]) : ConjFact T rot := by
  choose κ h1 h2 using fun i => conj_letter F hlimb i (conj_point L hL hU M71 hT S hq hna hat i)
  have hsat : ∀ i, T.satellite i → T.satellite (κ i) := fun i hi => by
    by_contra hk
    -- the copy `κ i` is primitive: disjoint type at its center, hence at the center of `i`
    let o : M := ⟨0, zero_mem_M⟩
    have ho : conjM o = o := Subtype.ext (map_zero _)
    have hna' := hna _ hk
    obtain ⟨E, V, k1, k2, k3⟩ := hT [] (κ i) hna' o
    have e1 : per T [] (κ i) = T.period (κ i) := by simp [per, TuningData.wordPeriod]
    have e2 : pt T [] (κ i) o = (T.τ (κ i) o : M) := by simp [pt, TuningData.comp]
    rw [e1, e2] at k1 k2 k3
    have hd : DisjType (T.τ (κ i) o : M) (T.period (κ i)) := by
      refine ⟨by have := T.two_le_period (κ i); omega, E, V, topQL k1, k2.2.1, fun s t hs ht => ?_⟩
      rw [k3]; exact SP.prime _ hna' o s (by omega) t ht hs.ne
    have hd' := disjType_conj hd
    have e3 : T.τ (κ i) o = conjM (T.τ i o) := by rw [← h2, ho]
    rw [e3, show σ (conjM (T.τ i o) : M) = (T.τ i o : M) from ss _, h1] at hd'
    obtain ⟨u, y, hu, hu2, hp, hc⟩ := L.disj _ _ hd'
    exact hu2 (word_of_mem hu (Subtype.ext hc) hp.le ▸ hat i hi)
  refine ⟨κ, fun i => ⟨h1 i, hsat i, fun hi hr => ?_, h2 i⟩⟩
  let q : M := ⟨1 / 4, quarter_mem_M⟩
  have hqq : conjM q = q := Subtype.ext (by change σ (1 / 4) = 1 / 4; simp [Complex.conj_ofNat])
  have hroot : T.root [κ i] = σ (T.root [i]) := by
    have := congrArg Subtype.val (h2 i q)
    rw [hqq] at this; exact this
  rw [S.root_one i hi, S.root_one _ (hsat i hi)] at hroot
  have h3 : σ (Chart.cardioid (Chart.e (rot i))) = Chart.cardioid (Chart.e (-rot i)) := by
    rw [← conj_e]; simp [Chart.cardioid, Complex.conj_ofNat]
  rw [h3] at hroot
  obtain ⟨n, hn⟩ := e_eq (cardioid_inj (Chart.norm_e _).le (Chart.norm_e _).le hroot)
  have h4 : |(n : ℝ)| < 1 := by
    rw [show (n : ℝ) = rot (κ i) + rot i by linarith]
    exact (abs_add_le _ _).trans_lt (by linarith [hhalf _ (hsat i hi)])
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [hn, h5]; simp

end MLC.Lit
