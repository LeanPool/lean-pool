/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FbrD
public import LeanPool.MandelbrotLocalConnectivity.TnAC
public import LeanPool.MandelbrotLocalConnectivity.TnBB

/-! # The tuning data, package M, I: two critical value sectors at one parameter

Paper proof: `notes-review/TunPackages-proof.md`, M1 to M3.
* `Inn c n t t' y A`: the critical value sector at `y` with a connected invariant set `A` that
  contains `c` and `y`; `exists_inn`: every parameter of the copy has it, **the root too** (there
  `A` is the image of the critical component, with `y`);
* `tri`: two such sectors are equal or strictly nested;
* `Deep n t t' m s s'`: `n ∣ m`, `s, s' ∈ (t, t')`, and `2^(in) s` stays in the two arcs of level
  `n`;
* **`deep_of`**: if the sectors are nested at one parameter of the outer copy, off its root, then
  `Deep`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.FinOrb MLC.Centers
open MLC.Tun (Po Co)
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {n m : ℕ} {t t' s s' : ℝ} {r u c y v : ℂ} {A A₂ : Set ℂ}

/-! ## 1. The critical component at any root -/

/-! ## 2. The inner data -/

/--
the critical value sector at `y`, with a connected invariant set `A ∋ c, y` in which `y` is the
only landing point of a ray fixed by `2^n`
-/
structure Inn (c : ℂ) (n : ℕ) (t t' : ℝ) (y : ℂ) (A : Set ℂ) : Prop where
  crit : Crit (Rb c) (fill c) (f c) n c y t t'
  conn : IsPreconnected A
  sub : A ⊆ fill c
  cmem : c ∈ A
  ymem : y ∈ A
  maps : MapsTo (f c)^[n] A A
  fix : ∀ (x : ℂ) (θ : ℝ), (∃ k : ℤ, 2 ^ n * θ = θ + k) → Ld (Rb c) θ x → x ∈ A → x = y

lemma zero_mem {y y' α β e : ℂ} {U' W : Set ℂ} (Z : Zero c n t t' y y' α U' W e β) : c ∈ M := by
  obtain ⟨V, hV⟩ := Z.top; exact mem_M_of Z.hn hV Z.zero

/-- off the root: the small filled set at the critical value -/
lemma inn_zero {y y' α β e : ℂ} {U' W : Set ℂ} (Z : Zero c n t t' y y' α U' W e β) :
    Inn c n t t' y (Kf (f c)^[n] U') :=
  by
  have hc := zero_mem Z
  have X := hyps.dyn hc
  obtain ⟨U, D⟩ := Z.D
  have he : e ∈ Kf (f c)^[n] U' := fun k =>
    by
    rcases k with _ | k
    · exact McL.QE.memU D.ql
    · rw [Function.iterate_succ_apply, D.val]; exact Z.val k
  refine
    ⟨D.crit,
      McL.QE.conn D.ql (Pseudo.f_iter_diff c n).continuous (Pseudo.isOpenMap_iter c n) he,
      fun z hz => by rw [D.Kf] at hz; exact hz.1, Z.val, Z.ymem, fun z hz => Kf_maps hz,
      fun x θ ⟨k, hk⟩ hl hx => ?_⟩
  have hf : (f c)^[n] x = x := by
    have h1 := X.ld_iter hl n
    rw [hk] at h1; exact tendsto_nhds_unique h1 (X.ld_add k hl)
  exact (Z.fixed hx hf).resolve_right fun h => X.noray hyps.jan D.crit D.pull hk (h ▸ hl)

/--
at the root: the image of the critical component, with `y`. No ray lands at another point of it.
-/
lemma inn_root (P : Po n t t' r) :
    ∃ y A, Inn r n t t' y A ∧ ∀ (x : ℂ) (θ : ℝ), Ld (Rb r) θ x → x ∈ A → x = y :=
  by
  have hr := P.root_mem
  obtain ⟨p, q, y, l, D, hq, hq0, e, C, hd⟩ := root_data P
  obtain ⟨B, b⟩ := exists_basin' hr D hq0 hq e hd C
  have hs : ∀ (x : ℂ) (θ : ℝ), Ld (Rb r) θ x → x ∈ insert y B → x = y := fun x θ hl hx =>
    hx.resolve_right fun h => not_int hr hl (b.int h)
  refine
    ⟨y, insert y B,
      ⟨C, b.conn.subset_closure (subset_insert _ _) (insert_subset b.clos subset_closure),
        ?_, mem_insert_of_mem _ b.mem, mem_insert _ _, ?_, fun x θ _ => hs x θ⟩,
      hs⟩
  · rintro z (rfl | h); exacts [C.mem, int_fill (b.int h)]
  · rintro z (rfl | h)
    · rw [C.fix]; exact mem_insert _ _
    · exact mem_insert_of_mem _ (b.maps h)

/-- **Every parameter of the copy has inner data.** -/
theorem exists_inn (P : Po n t t' r) (hc : c ∈ Co n t t' r) : ∃ y A, Inn c n t t' y A := by
  by_cases h : c = r
  · subst h; obtain ⟨y, A, h, -⟩ := inn_root P; exact ⟨y, A, h⟩
  · obtain ⟨y, y', α, U', W, e, β, Z⟩ := exists_zero P hc h
    exact ⟨y, _, inn_zero Z⟩

/-! ## 3. Two sectors -/

/-- the angles at a base point in the other sector -/
lemma angs_in (hc : c ∈ M) (C : Crit (Rb c) (fill c) (f c) n c y t t')
    (C₂ : Crit (Rb c) (fill c) (f c) m c v s s') (h : v ∈ Sec (Rb c) y t t') :
    s ∈ Ioo t t' ∧ s' ∈ Ioo t t' :=
  by
  have X := hyps.dyn hc
  obtain ⟨k, hk⟩ := X.ray_sec hyps.jan C C₂.mem h C₂.land
  obtain ⟨k', hk'⟩ := X.ray_sec hyps.jan C C₂.mem h C₂.land'
  exact
    ⟨StarRot.Dyn.in01 C₂.pos (C₂.lt.trans C₂.lt_one) C.pos C.lt_one hk,
      StarRot.Dyn.in01 (C₂.pos.trans C₂.lt) C₂.lt_one C.pos C.lt_one hk'⟩

/-- `sec_sub` for two periods -/
lemma sub_sec (hc : c ∈ M) (C : Crit (Rb c) (fill c) (f c) n c y t t')
    (C₂ : Crit (Rb c) (fill c) (f c) m c v s s') (h : v ∉ Sec (Rb c) y t t') :
    Sec (Rb c) y t t' ⊆ Sec (Rb c) v s s' :=
  by
  have X := hyps.dyn hc
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have q1 := C₂.pos; have q2 := C₂.lt; have q3 := C₂.lt_one
  refine
    comp_sub
      (X.avoid C₂.mem (by linarith) (θ := (s + s') / 2) ⟨by linarith, by linarith⟩ one_pos)
      isPreconnected_connectedComponentIn (fun w hw h2 => ?_) C.crit C₂.crit
  rcases h2 with h2 | h2
  · exact
      disjoint_left.1
        (X.ry_sec hyps.jan C.mem C.lt (by linarith) C.land C.land' C₂.mem h C₂.land fun _ =>
          C.none)
        h2 hw
  · exact
      disjoint_left.1
        (X.ry_sec hyps.jan C.mem C.lt (by linarith) C.land C.land' C₂.mem h C₂.land'
          fun _ => C.none)
        h2 hw

/-- a connected set that meets the sector and is not in it contains the base point -/
lemma base_of (hc : c ∈ M) (C : Crit (Rb c) (fill c) (f c) n c y t t') {T : Set ℂ}
    (hT : IsPreconnected T) (hTK : T ⊆ fill c) {a b : ℂ} (ha : a ∈ T)
    (ha' : a ∈ Sec (Rb c) y t t') (hb : b ∈ T) (hb' : b ∉ Sec (Rb c) y t t') : y ∈ T :=
  by
  by_contra h
  exact hb' (in_sec hc C hT (fun z hz => ⟨hTK hz, fun e => h (e ▸ hz)⟩) ha ha' hb)

/-- **Two sectors are equal or nested.** -/
theorem tri (hc : c ∈ M) (I : Inn c n t t' y A) (I₂ : Inn c m s s' v A₂) :
    (y = v ∧ n = m ∧ t = s ∧ t' = s') ∨
      (v ∈ Sec (Rb c) y t t' ∧ s ∈ Ioo t t' ∧ s' ∈ Ioo t t' ∧ v ∈ A) ∨
        (y ∈ Sec (Rb c) v s s' ∧ t ∈ Ioo s s' ∧ t' ∈ Ioo s s' ∧ y ∈ A₂) :=
  by
  have X := hyps.dyn hc
  have C := I.crit; have C₂ := I₂.crit
  by_cases h1 : v ∈ Sec (Rb c) y t t'
  · obtain ⟨a1, a2⟩ := angs_in hc C C₂ h1
    refine
      Or.inr
        (Or.inl ⟨h1, a1, a2, base_of hc C₂ I.conn I.sub I.cmem C₂.crit I.ymem fun h2 => ?_⟩)
    exact lt_asymm a1.1 (angs_in hc C₂ C h2).1.1
  by_cases h2 : y ∈ Sec (Rb c) v s s'
  · obtain ⟨a1, a2⟩ := angs_in hc C₂ C h2
    exact
      Or.inr (Or.inr ⟨h2, a1, a2, base_of hc C I₂.conn I₂.sub I₂.cmem C.crit I₂.ymem h1⟩)
  left
  have e1 : t = s :=
    le_antisymm
      (X.sec_le hyps.jan C₂.mem C₂.pos C₂.lt C₂.lt_one C.mem C.pos C.lt C.lt_one C.land
        C.land' (sub_sec hc C₂ C h2))
      (X.sec_le hyps.jan C.mem C.pos C.lt C.lt_one C₂.mem C₂.pos C₂.lt C₂.lt_one C₂.land
        C₂.land' (sub_sec hc C C₂ h1))
  subst e1
  have e2 : y = v := tendsto_nhds_unique C.land C₂.land
  subst e2
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rcases lt_trichotomy n m with h | h | h
    · obtain ⟨k, hk⟩ := C.per; exact absurd hk (C₂.exact n C.hn h k)
    · exact h
    · obtain ⟨k, hk⟩ := C₂.per; exact absurd hk (C.exact m C₂.hn h k)
  · rcases lt_trichotomy t' s' with h | h | h
    · exact absurd C.land' (C₂.none t' ⟨C.lt, h⟩)
    · exact h
    · exact absurd C₂.land' (C.none s' ⟨C₂.lt, h⟩)

/-! ## 4. The angles of the inner level -/

/-- the pair `(s, s')` of period `m` is a deeper level of `(t, t')`, of period `n` -/
structure Deep (n : ℕ) (t t' : ℝ) (m : ℕ) (s s' : ℝ) : Prop where
  dvd : n ∣ m
  mem : s ∈ Ioo t t'
  mem' : s' ∈ Ioo t t'
  arc :
    ∀ i : ℕ,
      ∃ k : ℤ,
        2 ^ (n * i) * s + k ∈ Ioo t (t + (t' - t) / 2 ^ n) ∨
          2 ^ (n * i) * s + k ∈ Ioo (t' - (t' - t) / 2 ^ n) t'

/-- the periods are different -/
lemma Deep.ne (D : Deep n t t' m s s') (P : Po n t t' r) (P₂ : Po m s s' u) : n ≠ m :=
  by
  rintro rfl
  obtain ⟨k, hk⟩ := D.arc 0
  obtain ⟨a, ha⟩ := P.per; obtain ⟨a', ha'⟩ := P.per'; obtain ⟨b, hb⟩ := P₂.per
  have hn := npos P
  rw [mul_zero, pow_zero, one_mul] at hk
  have hb' : (2 : ℝ) ^ n * (s + k) = s + k + ((b + 2 ^ n * k - k : ℤ) : ℝ) := by
    push_cast; linear_combination hb
  have hl : t' - t < 1 := by linarith [P.pos, P.lt_one]
  rcases hk with hk | hk
  · exact (StarRot.arith hn hl ha hb').1 hk
  · exact (StarRot.arith hn hl ha' hb').2 hk

/-- **The inner level**, from one parameter of the outer copy off its root. -/
theorem deep_of {y y' α β e : ℂ} {U' W : Set ℂ} (hn2 : 2 ≤ n) (Z : Zero c n t t' y y' α U' W e β)
  (C₂ : Crit (Rb c) (fill c) (f c) m c v s s') (hv : v ∈ Sec (Rb c) y t t') (hvA : v ∈ Kf (f c)^[n]
  U') : Deep n t t' m s s' := by
  have hc := zero_mem Z
  have X := hyps.dyn hc
  obtain ⟨U, D⟩ := Z.D
  have C := D.crit
  -- `v` is not on the cycle of `y`
  have hoff : ∀ j, v ≠ (f c)^[j] y := fun j h => by
    refine C.orb j (fun h2 => ?_) (h ▸ hv)
    exact connectedComponentIn_subset _ _ hv (Or.inl (Or.inl (h.trans h2)))
  have hoff' : ∀ j, (f c)^[j] v ≠ y := fun j h => hoff (m * j - j) (by rw [← h, back C₂.hn C₂.fix])
  refine ⟨?_, (angs_in hc C C₂ hv).1, (angs_in hc C C₂ hv).2, fun i => ?_⟩
  · by_contra hd
    have hb : 0 < m % n := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hb' : m % n < n := Nat.mod_lt _ (by omega)
    -- points of the set at `c` come from the set at `0`
    have pre : ∀ w ∈ Kf (f c)^[n] U', ∃ x ∈ Kf (f c)^[n] W, f c x = w := fun w hw => by
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) two_pos
      have hx : f c x = w := by change x ^ 2 + c = w; rw [hx]; ring
      exact ⟨x, by rw [Z.pre]; change f c x ∈ Kf (f c)^[n] U'; rwa [hx], hx⟩
    obtain ⟨x₁, a1, a2⟩ := pre v hvA
    have h1 : v ∈ (f c)^[1] '' Kf (f c)^[n] W := ⟨x₁, a1, a2⟩
    have h2 : (f c)^[n * (m / n)] v ∈ Kf (f c)^[n] U' := by
      rw [Function.iterate_mul]
      intro k; rw [← Function.iterate_add_apply]; exact hvA _
    obtain ⟨x₂, b1, b2⟩ := pre _ h2
    have h3 : (f c)^[m % n + 1] x₂ = v := by
      rw [Function.iterate_succ_apply, b2, ← Function.iterate_add_apply, Nat.mod_add_div]; exact
        C₂.fix
    have key : ∃ j, v = (f c)^[j] β := by
      rcases Nat.lt_or_ge (m % n + 1) n with h | h
      · exact ⟨_, (Z.meet (i := 1) (by omega) h h1 ⟨x₂, b1, h3⟩).2.1⟩
      · have e1 : m % n + 1 = n := by omega
        rw [e1] at h3
        exact ⟨_, (Z.meet (i := 0) one_pos (by omega) ⟨v, h3 ▸ Kf_maps b1, rfl⟩ h1).2.1⟩
    obtain ⟨j, hj⟩ := key
    rw [Z.β_eq, ← Function.iterate_add_apply] at hj
    exact hoff _ hj
  · have h1 : (f c)^[n * i] v ∈ closure (Sec' (Rb c) n y y' t t') :=
    by rw [D.Kf] at hvA; rw [Function.iterate_mul]; exact hvA.2 i
    have h2 : (f c)^[n * i] v ∈ fill c := X.mem_iter C₂.mem _
    have h3 := (X.closure_K C D.pull h2 h1).resolve_right (by
      rintro (h | h)
      · exact hoff' _ h
      · refine hoff' (n + n * i) ?_
        rw [Function.iterate_add_apply, h]; exact D.pull.map')
    exact X.ray_sec' hyps.jan C D.pull h2 h3 (X.ld_iter C₂.land _)

end MLC.Tn
