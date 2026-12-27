/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.McLE
public import LeanPool.MandelbrotLocalConnectivity.FbrB
public import LeanPool.MandelbrotLocalConnectivity.MilSE
public import LeanPool.MandelbrotLocalConnectivity.RenRedD

/-! # The angles of the deeper levels

notes-review/Fibers-proof.md, Section 5 (Lemma E). `t, t'` are the angles of a level, of period
`n`, `s, s'` those of a deeper level. Then `2^(i n) s` and `2^(i n) s'` are, modulo `1`, in the
two arcs `(t, t + ε)`, `(t' - ε, t')`, `ε = (t' - t)/2^n`, for every `i` (`Cx.deep`).
The proof is at the parameter `c`: its critical value is in the small filled Julia set `K` of the
outer level, so `K` is connected; `K` contains the outer root point, which is not in the inner
sector; so `K` contains the inner root point. -/

public section

open Set Filter Topology Metric

noncomputable section

namespace MLC.StarRot.Dyn
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g)
  {y y' α c w : ℂ} {n : ℕ} {t t' θ : ℝ}
include X

/-- the rays at a point of the sector have their angles in the arc -/
lemma ray_sec (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t') (hw : w ∈ K)
    (hws : w ∈ Sec r y t t') (hθ : Ld r θ w) : ∃ k : ℤ, θ + k ∈ Ioo t t' :=
  by
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have hne : w ≠ y := fun h => connectedComponentIn_subset _ _ hws (Or.inl (Or.inl h))
  have h1 : ry r w θ ⊆ Sec r y t t' :=
    by
    refine
      comp_sub (X.avoid C.mem (by linarith) ⟨by linarith, by linarith⟩ one_pos)
        (X.ry_conn hθ) (fun v hv => ?_) (Or.inl rfl) hws
    rintro (h | h)
    · exact disjoint_left.1 (X.ry_disj hw C.mem hθ C.land hne) hv h
    · exact disjoint_left.1 (X.ry_disj hw C.mem hθ C.land' hne) hv h
  exact
    X.angle_sec hJ C.mem C.lt (by linarith) C.land C.land' one_pos
      (h1 (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))

/-- the rays at a point of `Sec'` have their angles in the two arcs -/
lemma ray_sec' (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t')
    (Q : Pull r K P n y y' α t t') (hw : w ∈ K) (hws : w ∈ Sec' r n y y' t t')
    (hθ : Ld r θ w) :
    ∃ k : ℤ,
      θ + k ∈ Ioo t (t + (t' - t) / 2 ^ n) ∨ θ + k ∈ Ioo (t' - (t' - t) / 2 ^ n) t' :=
  by
  have hno := connectedComponentIn_subset _ _ hws
  have hne : w ≠ y := fun h => hno (Or.inl (Or.inl (Or.inl h)))
  have hne' : w ≠ y' := fun h => hno (Or.inr (Or.inl (Or.inl h)))
  have h1 : ry r w θ ⊆ Sec' r n y y' t t' :=
    by
    refine comp_sub (X.mid_mem C Q) (X.ry_conn hθ) (fun v hv => ?_) (Or.inl rfl) hws
    rintro ((h | h) | h | h)
    · exact disjoint_left.1 (X.ry_disj hw C.mem hθ C.land hne) hv h
    · exact disjoint_left.1 (X.ry_disj hw C.mem hθ C.land' hne) hv h
    · exact disjoint_left.1 (X.ry_disj hw Q.mem' hθ Q.land hne') hv h
    · exact disjoint_left.1 (X.ry_disj hw Q.mem' hθ Q.land' hne') hv h
  exact X.angle_sec' hJ C Q one_pos (h1 (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))

/-- a point of `K` in the closure of `Sec'` is in `Sec'` or one of the two ends -/
lemma closure_K (C : Crit r K P n c y t t') (Q : Pull r K P n y y' α t t') (hw : w ∈ K)
    (h : w ∈ closure (Sec' r n y y' t t')) : w ∈ Sec' r n y y' t t' ∨ w = y ∨ w = y' :=
  by
  by_contra! h1
  refine h1.1 (X.closure_sec' C Q h ?_)
  rintro ((h | h) | h | h)
  exacts [h1.2.1 (X.mem_K_ry hw h), h1.2.1 (X.mem_K_ry hw h), h1.2.2 (X.mem_K_ry hw h),
    h1.2.2 (X.mem_K_ry hw h)]

end MLC.StarRot.Dyn

namespace MLC.Fbr
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot
  MLC.WakeD MLC.MilS
open MLC.Crossing (rayG cut ExtMap)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Fib (PLands Portrait Copies copyM RFiber Sep IsRat piece four mid)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {T : TuningData}
  {c r x y w z l : ℂ} {n p q : ℕ} {s s' t t' : ℝ} {u v : List T.P}

/-- without parabolic cycles there is no fixed point of `f^n` of multiplier `1` -/
lemma simple_of (h : ∀ (p q : ℕ) (y l : ℂ), IsCycle c p y l → 0 < q → ¬IsPrimitiveRoot l q)
    (hn : 0 < n) : Simple c n := fun z h1 h2 =>
  by
  obtain ⟨p, q, l, D, hq, hl⟩ := cyc_of_one hn h1 h2
  exact h p q z l D hq hl

/-- the second angle of a critical value sector has the same exact period -/
lemma perAng' (I : Itf Φ Y R) (hc : c ∈ M) (C : Crit (R c) (fill c) (f c) n c y t t') :
    PerAng n t' := by
  refine ⟨C.per', fun k hk hkn m hm => ?_⟩
  obtain ⟨m', hm'⟩ :=
    (orbit_data I.jan I.rays I.boe I.eq I.land hc hk ⟨m, hm⟩ C.land').2.2.2 0 t C.land
  exact C.exact k hk hkn m' hm'

/-- the exact period along the orbit -/
lemma perAng_iter {θ : ℝ} (hn : 0 < n) (h : PerAng n θ) (j : ℕ) : PerAng n (2 ^ j * θ) := by
  obtain ⟨⟨m, hm⟩, h2⟩ := h
  refine ⟨⟨2 ^ j * m, by push_cast; linear_combination (2 : ℝ) ^ j * hm⟩, fun k hk hkn m' hm' => ?_⟩
  -- go once around the orbit
  obtain ⟨a, ha⟩ := pow_per ⟨m, hm⟩ j
  have e : (2 : ℝ) ^ (n * j - j) * (2 ^ j * θ) = (2 ^ n) ^ j * θ := by
    rw [← mul_assoc, ← pow_add, ← pow_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hn)]
  refine h2 k hk hkn (2 ^ (n * j - j) * m' + a - 2 ^ k * a) ?_
  push_cast
  linear_combination (2 : ℝ) ^ (n * j - j) * hm' - (2 ^ k - 1) * e + (1 - 2 ^ k) * ha

/--
the orbit of the critical value is in the closure of `Sec'`, for a parameter of the copy that is
not the root
-/
lemma orbit_sec' (H : Hyps Φ Y R) (hc : c ∈ M) {y y' : ℂ}
    (C : Crit (R c) (fill c) (f c) n c y t t') (h1 : y' ∈ fill c)
    (h2 : Lands R c (t + (t' - t) / 2 ^ n) y') (h3 : Lands R c (t' - (t' - t) / 2 ^ n) y')
    {k : ℕ}
    (hk : Thurston.z c (k * n + 1) ∈ closure (piece R (four n t t') (mid n t t') c)) :
    ((f c)^[n])^[k] c ∈ closure (Sec' (R c) n y y' t t') :=
  by
  have e : ((f c)^[n])^[k] c = Thurston.z c (k * n + 1) :=
    by
    rw [← Function.iterate_mul, mul_comm n k]
    change _ = (f c)^[k * n + 1] 0
    rw [Function.iterate_add_apply, Function.iterate_one]; congr 1; simp [f]
  rw [e]; exact closure_mono (H.piece_sub hc C h1 h2 h3) hk

/-- **Lemma E**, the statement at the parameter `c`. -/
theorem deep (I : Itf Φ Y R) (H : Hyps Φ Y R) (hc : c ∈ M) {n' : ℕ} {y y₂ : ℂ} (hs : Simple c n)
    (C : Crit (R c) (fill c) (f c) n c y t t') (C₂ : Crit (R c) (fill c) (f c) n' c y₂ s s')
    (hcop : ∀ k : ℕ, Thurston.z c (k * n + 1) ∈ closure (piece R (four n t t') (mid n t t') c))
        (hnn : n < n') (h1 : t < s) (h2 : s' < t') (i : ℕ) {θ : ℝ} (hθ : θ = s ∨ θ = s') :
    ∃ k : ℤ, 2 ^ (n * i) * θ + k ∈ Ioo t (t + (t' - t) / 2 ^ n) ∨ 2 ^ (n * i) * θ + k ∈ Ioo (t' -
        (t' - t) / 2 ^ n) t' := by
  have X := H.dyn hc
  obtain ⟨y', α, U', U, e, D⟩ := H.data hc hs C
  have Q := D.pull
  have hcF : c ∈ fill c := X.mem_iter (zero_fill hc) 1 |> fun h => by simpa [f] using h
  have hcK : c ∈ HC.Kf (f c)^[n] U' := by
    rw [D.Kf]; exact ⟨hcF, fun k => orbit_sec' H hc C Q.mem' Q.land Q.land' (hcop k)⟩
  have hyK : y ∈ HC.Kf (f c)^[n] U' := QE.fix_mem D.ymem C.fix
  have he : e ∈ HC.Kf (f c)^[n] U' := fun k => by
    rcases k with _ | k
    · exact McL.QE.memU D.ql
    · rw [Function.iterate_succ_apply, D.val]; exact hcK k
  have hconn : IsPreconnected (HC.Kf (f c)^[n] U') := McL.QE.conn D.ql (Pseudo.f_iter_diff c
      n).continuous (HC.isOpenMap_iter c n) he
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have q1 := C₂.pos; have q2 := C₂.lt; have q3 := C₂.lt_one
  have hyS : y ∉ StarRot.Sec (R c) y₂ s s' := fun h => by
    obtain ⟨k, hk⟩ := X.ray_sec I.jan C₂ C.mem h C.land
    have a1 : (0 : ℝ) < k := by linarith [hk.1]
    have a2 : (k : ℝ) < 1 := by linarith [hk.2]
    have : (0 : ℤ) < k := by exact_mod_cast a1
    have : k < (1 : ℤ) := by exact_mod_cast a2
    omega
  -- the inner root point is in `K`
  have hy₂ : y₂ ∈ HC.Kf (f c)^[n] U' := by
    by_contra hno
    have hsub : HC.Kf (f c)^[n] U' ⊆ (ry (R c) y₂ s ∪ ry (R c) y₂ s')ᶜ := fun w hw h => by
      have hwF : w ∈ fill c := by rw [D.Kf] at hw; exact hw.1
      have : w = y₂ := by rcases h with h | h <;> exact X.mem_K_ry hwF h
      exact hno (this ▸ hw)
    have h3 := C₂.crit
    rw [StarRot.Sec] at h3 hyS
    rw [connectedComponentIn_eq h3] at hyS
    exact hyS (hconn.subset_connectedComponentIn hcK hsub hyK)
  have hl : Lands R c θ y₂ := by rcases hθ with rfl | rfl; exacts [C₂.land, C₂.land']
  have hper : PerAng n' θ := by
    rcases hθ with rfl | rfl
    · exact ⟨C₂.per, C₂.exact⟩
    · exact perAng' I hc C₂
  have hli : Lands R c (2 ^ (n * i) * θ) (((f c)^[n])^[i] y₂) :=
      by rw [← Function.iterate_mul]; exact X.ld_iter hl _
  rw [D.Kf] at hy₂
  -- the orbit does not meet the two ends
  have hne : ∀ j : ℕ, ((f c)^[n])^[j] y₂ ≠ y := fun j h => by
    have h4 : Lands R c (2 ^ (n * j) * θ) y := by
      rw [← h, ← Function.iterate_mul]
      exact X.ld_iter hl _
    obtain ⟨m, hm⟩ := (orbit_data I.jan I.rays I.boe I.eq I.land hc C.hn C.per C.land).2.2.2 0 _ h4
    have h5 : PerAng n' (2 ^ (n * j) * θ) := perAng_iter C₂.hn hper (n * j)
    exact h5.2 n C.hn hnn m hm
  have hne' : ((f c)^[n])^[i] y₂ ≠ y' := fun h => hne (i + 1) (by rw
      [Function.iterate_succ_apply', h, Q.map'])
  have hxK : ((f c)^[n])^[i] y₂ ∈ fill c := by
    rw [← Function.iterate_mul]
    exact X.mem_iter hy₂.1 _
  exact X.ray_sec' I.jan C Q hxK
    ((X.closure_K C Q hxK (hy₂.2 i)).resolve_right fun h => h.elim (hne i) hne') hli

end MLC.Fbr
