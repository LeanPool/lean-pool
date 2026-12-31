/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortSeven

/-!
# The five-row retained core

The two deleted lists r and s used in the local lemmas already exclude
the ports. The function H puts back one row and one column. No change of
weights or identification of the row and column labels is required.
-/

@[expose] public section
namespace PortPermanent.Peel.Five

variable {n : Nat}

/-- The permanent after prepending row u and column v to the retained lists. -/
def H (A : Matrix n n) (r s : List (Fin n)) (u v : Fin n) : Int :=
  permanentOn A (u :: remaining r) (v :: remaining s)

/-- The interior constraints for a putative order-five core with support at most ten. -/
structure Core (A : Matrix n n) (r s : List (Fin n)) (a b : Fin n) : Prop where
  /-- Exactly three interior rows remain. -/
  nr : (remaining r).length = 3
  /-- Exactly three interior columns remain. -/
  ns : (remaining s).length = 3
  /-- The permanent of the interior block is zero. -/
  zero : minor A r s = 0
  /-- Restoring row a and column a gives zero permanent. -/
  aa : H A r s a a = 0
  /-- Restoring row b and column b gives zero permanent. -/
  bb : H A r s b b = 0
  /-- Restoring row a and column b gives nonzero permanent. -/
  ab : H A r s a b ≠ 0
  /-- Restoring row b and column a gives nonzero permanent. -/
  ba : H A r s b a ≠ 0
  /-- Each interior row has degree at least two when both port columns are included. -/
  rows : ∀ i, i ∉ r → 2 ≤ degree A s i + mark (A i a) + mark (A i b)
  /-- Each interior column has degree at least two when both port rows are included. -/
  cols : ∀ j, j ∉ s → 2 ≤ degree (transpose A) r j + mark (A a j) + mark (A b j)
  /-- The support of the interior and the four port strips totals at most ten. -/
  cost : support A r s + degree A s a + degree A s b +
    degree (transpose A) r a + degree (transpose A) r b ≤ 10

variable {A : Matrix n n} {r s t : List (Fin n)} {a b i j k l u v : Fin n}

theorem H_transpose (A : Matrix n n) (r s : List (Fin n)) (u v : Fin n) :
    H A r s u v = H (transpose A) s r v u :=
  permanentOn_transpose A _ _

theorem Core.dual (p : Core A r s a b) : Core (transpose A) s r a b := by
  refine ⟨p.ns, p.nr, (minor_transpose A r s).symm.trans p.zero,
    (H_transpose A r s a a).symm.trans p.aa, (H_transpose A r s b b).symm.trans p.bb,
    fun h => p.ba ((H_transpose A r s b a).trans h),
    fun h => p.ab ((H_transpose A r s a b).trans h), p.cols, p.rows, ?_⟩
  rw [← support_transpose A r s, transpose_transpose]
  have h := p.cost
  omega

theorem left_port (d : List (Fin n)) (a b : Fin n) (ab : a ≠ b)
    (ha : a ∉ d) : (remaining (b :: d)).Perm (a :: remaining (a :: b :: d)) :=
  remaining_cons_perm (b :: d) a (by simp [ab, ha])

theorem right_port (d : List (Fin n)) (a b : Fin n) (ab : a ≠ b)
    (hb : b ∉ d) : (remaining (a :: d)).Perm (b :: remaining (a :: b :: d)) := by
  have p : (b :: a :: d).Perm (a :: b :: d) := List.Perm.swap _ _ _
  exact (remaining_cons_perm (a :: d) b (by simp [Ne.symm ab, hb])).trans
    (List.Perm.cons b (remaining_perm_of_mem_iff (fun _ => p.mem_iff)))

theorem port_degree (A : Matrix n n) (s : List (Fin n)) (a b i : Fin n)
    (ab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) :
    degree A s i = degree A (a :: b :: s) i + mark (A i a) + mark (A i b) := by
  rw [degree_step A s i b hb, degree_step A (b :: s) i a (by simp [ab, ha])]
  omega

theorem of_cross {c : Int} (p : CrossOn A r s a b c)
    (nr : (remaining r).length = 5) (hr : Thick A r s a b)
    (hc : Thick (transpose A) s r a b) (cost : support A r s ≤ 10) :
    Core A (a :: b :: r) (a :: b :: s) a b := by
  have ra := left_port r a b p.distinct p.ra
  have rb := right_port r a b p.distinct p.rb
  have ca := left_port s a b p.distinct p.ca
  have cb := right_port s a b p.distinct p.cb
  have ar : a ∉ b :: r := by simp [p.distinct, p.ra]
  have ac : a ∉ b :: s := by simp [p.distinct, p.ca]
  refine ⟨?_, ?_, p.interior, (permanentOn_perm A ra ca).symm.trans p.second,
    (permanentOn_perm A rb cb).symm.trans p.first, ?_, ?_, ?_, ?_, ?_⟩
  · have h₁ := size_step r b p.rb
    have h₂ := size_step (b :: r) a ar
    omega
  · have h₁ := size_step s b p.cb
    have h₂ := size_step (b :: s) a ac
    have sq := p.square
    omega
  · exact fun h => p.nonzero (p.backward.symm.trans ((permanentOn_perm A ra cb).trans h))
  · exact fun h => p.nonzero (p.forward.symm.trans ((permanentOn_perm A rb ca).trans h))
  · intro i hi
    rw [← port_degree A s a b i p.distinct p.ca p.cb]
    exact hr i ⟨fun bad => hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ bad)),
      fun e => hi (List.mem_cons.mpr (.inl e)),
      fun e => hi (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl e)))⟩
  · intro j hj
    have h := port_degree (transpose A) r a b j p.distinct p.ra p.rb
    simp only [transpose_apply] at h
    rw [← h]
    exact hc j ⟨fun bad => hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ bad)),
      fun e => hj (List.mem_cons.mpr (.inl e)),
      fun e => hj (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl e)))⟩
  · rw [support_row A r s b p.rb, support_row A (b :: r) s a ar,
      support_col A (a :: b :: r) s b p.cb,
      support_col A (a :: b :: r) (b :: s) a ac,
      port_degree A s a b a p.distinct p.ca p.cb,
      port_degree A s a b b p.distinct p.ca p.cb] at cost
    omega

theorem entry_of_degree (pos : 1 ≤ degree A s i) : ∃ j, j ∉ s ∧ A i j ≠ 0 := by
  apply Classical.byContradiction
  intro miss
  have zero : degree A s i = 0 := by
    unfold degree row
    apply (mass_zero_iff _ _).mpr
    intro k hk
    apply (mark_zero _).mpr
    exact Classical.byContradiction (fun ne => miss ⟨k, (mem_remaining s k).mp hk, ne⟩)
  omega

theorem unique_entry (one : degree A s i = 1) :
    ∃ j, j ∉ s ∧ A i j ≠ 0 ∧ Off A s i j := by
  obtain ⟨j, hj, nz⟩ := entry_of_degree (A := A) (s := s) (i := i) (by omega)
  rw [degree_step A s i j hj, mark_one nz] at one
  exact ⟨j, hj, nz, (off_iff A s i j).mpr (by omega)⟩

theorem degree_zero (zero : degree A s i = 0) (hj : j ∉ s) : A i j = 0 := by
  rw [degree_step A s i j hj] at zero
  exact (mark_zero _).mp (by omega)

theorem one_term (A : Matrix n n) (i v : Fin n) (rs cs : List (Fin n))
    (off : ∀ k, k ∈ cs → A i k = 0) :
    permanentOn A (i :: rs) (v :: cs) = A i v * permanentOn A rs cs := by
  rw [permanentOn_corner]
  have z := sum_vanish cs (fun k => A i k * permanentOn A rs (v :: cs.erase k))
    (fun k hk => by rw [off k hk, Int.zero_mul])
  rw [z, Int.add_zero]

theorem two_terms (A : Matrix n n) (i v j : Fin n) (rs cs : List (Fin n))
    (off : ∀ k, k ∈ cs → A i k = 0) :
    permanentOn A (i :: rs) (v :: j :: cs) =
      A i v * permanentOn A rs (j :: cs) + A i j * permanentOn A rs (v :: cs) := by
  rw [permanentOn_corner, List.map_cons, List.sum_cons]
  have z := sum_vanish cs (fun k => A i k * permanentOn A rs (v :: (j :: cs).erase k))
    (fun k hk => by rw [off k hk, Int.zero_mul])
  have head := permanentOn_perm_cols A rs (List.Perm.cons v (Laplace.erase_head j cs))
  rw [z, Int.add_zero, head]

theorem no_outer (p : Core A r s a b) (f g : Fin n → Int)
    (eq : ∀ u v, H A r s u v = g v * f u) : False := by
  have ga : g a ≠ 0 := by
    intro zero
    apply p.ba
    rw [eq b a, zero, Int.zero_mul]
  have fa := cancel_zero ga ((eq a a).symm.trans p.aa)
  apply p.ab
  rw [eq a b, fa, Int.mul_zero]

theorem front (r : List (Fin n)) (u i : Fin n) (hi : i ∉ r) :
    (u :: remaining r).Perm (i :: u :: remaining (i :: r)) :=
  (List.Perm.cons u (remaining_cons_perm r i hi)).trans (List.Perm.swap _ _ _)

theorem Core.positive (p : Core A r s a b) (hi : i ∉ r) : 1 ≤ degree A s i := by
  by_cases z : degree A s i = 0
  · exfalso
    apply no_outer p (fun u => permanentOn A (u :: remaining (i :: r)) (remaining s)) (A i)
    intro u v
    exact (permanentOn_perm_rows A (v :: remaining s) (front r u i hi)).trans
      (one_term A i v (u :: remaining (i :: r)) (remaining s)
        (fun k hk => degree_zero z ((mem_remaining s k).mp hk)))
  · omega

/-- Two different internal rows cannot both be supported within one
internal column. Their two-row expansion would factor every response. -/
theorem Core.no_pair (p : Core A r s a b) (hi : i ∉ r) (hl : l ∉ i :: r) (hj : j ∉ s)
    (oi : Off A s i j) (ol : Off A s l j) : False := by
  apply no_outer p
    (fun u => permanentOn A (u :: remaining (l :: i :: r)) (remaining (j :: s)))
    (fun v => A i v * A l j + A i j * A l v)
  intro u v
  let rs := u :: remaining (l :: i :: r)
  let cs := remaining (j :: s)
  have pr := (front r u i hi).trans (List.Perm.cons i (front (i :: r) u l hl))
  have pc := List.Perm.cons v (remaining_cons_perm s j hj)
  have off (w : Fin n) (h : Off A s w j) : ∀ k, k ∈ cs → A w k = 0 := by
    intro k hk
    have out := (mem_remaining (j :: s) k).mp hk
    exact h k (fun bad => out (List.mem_cons_of_mem _ bad))
      (fun e => out (List.mem_cons.mpr (.inl e)))
  refine (permanentOn_perm A pr pc).trans ?_
  change permanentOn A (i :: l :: rs) (v :: j :: cs) =
    (A i v * A l j + A i j * A l v) * permanentOn A rs cs
  rw [two_terms A i v j (l :: rs) cs (off i oi),
    one_term A l j rs cs (off l ol), one_term A l v rs cs (off l ol),
    Int.add_mul, Int.mul_assoc, Int.mul_assoc]

/-! The active columns in t may omit a column whose entire cofactor
row vanishes. All cofactors still use the original lists r and s. -/

/-- The expansion along column v using minors that also omit column k. -/
def inner (A : Matrix n n) (r s : List (Fin n)) (v k : Fin n) : Int :=
  ((remaining r).map fun i => A i v * minor A (i :: r) (k :: s)).sum

/-- The sum over columns outside t of row u weighted by the inner expansions for v. -/
def response (A : Matrix n n) (r s t : List (Fin n)) (u v : Fin n) : Int :=
  ((remaining t).map fun k => A u k * inner A r s v k).sum

/-- Both diagonal responses vanish and both crossed responses are nonzero. -/
structure Signals (A : Matrix n n) (r s t : List (Fin n)) (a b : Fin n) : Prop where
  /-- The response from row a to column a is zero. -/
  aa : response A r s t a a = 0
  /-- The response from row b to column b is zero. -/
  bb : response A r s t b b = 0
  /-- The response from row a to column b is nonzero. -/
  ab : response A r s t a b ≠ 0
  /-- The response from row b to column a is nonzero. -/
  ba : response A r s t b a ≠ 0

theorem border (zero : minor A r s = 0) (u v : Fin n) :
    H A r s u v = response A r s s u v := by
  change permanentOn A (remaining r) (remaining s) = 0 at zero
  rw [H, permanentOn_border, zero, Int.mul_zero, Int.zero_add]
  unfold response inner
  apply Laplace.sum_congr
  intro k _
  apply congrArg (fun z : Int => A u k * z)
  apply Laplace.sum_congr
  intro i _
  exact congrArg (fun z : Int => A i v * z) (permanentOn_erase_eq_minor A r s i k)

theorem signals_of_eq (p : Core A r s a b)
    (eq : ∀ u v, H A r s u v = response A r s t u v) : Signals A r s t a b :=
  ⟨(eq a a).symm.trans p.aa, (eq b b).symm.trans p.bb,
    fun h => p.ab ((eq a b).trans h), fun h => p.ba ((eq b a).trans h)⟩

theorem Core.all (p : Core A r s a b) : Signals A r s s a b :=
  signals_of_eq p (border p.zero)

theorem Core.prune (p : Core A r s a b) (hj : j ∉ s)
    (gone : ∀ i, i ∉ r → minor A (i :: r) (j :: s) = 0) :
    Signals A r s (j :: s) a b := by
  apply signals_of_eq p
  intro u v
  have z : inner A r s v j = 0 := by
    unfold inner
    apply sum_vanish
    intro i hi
    rw [gone i ((mem_remaining r i).mp hi), Int.mul_zero]
  rw [border p.zero]
  unfold response
  rw [Laplace.sum_perm (remaining_cons_perm s j hj) (fun k => A u k * inner A r s v k),
    List.map_cons, List.sum_cons, z, Int.mul_zero, Int.zero_add]

theorem response_pos (h : response A r s t u v ≠ 0) :
    1 ≤ degree A t u ∧ 1 ≤ degree (transpose A) r v := by
  constructor
  · by_cases z : degree A t u = 0
    · exfalso
      apply h
      unfold response
      apply sum_vanish
      intro k hk
      rw [degree_zero z ((mem_remaining t k).mp hk), Int.zero_mul]
    · omega
  · by_cases z : degree (transpose A) r v = 0
    · exfalso
      apply h
      unfold response
      apply sum_vanish
      intro k _
      have vanish : inner A r s v k = 0 := by
        unfold inner
        apply sum_vanish
        intro i hi
        have e : A i v = 0 := degree_zero (A := transpose A) z ((mem_remaining r i).mp hi)
        rw [e, Int.zero_mul]
      rw [vanish, Int.mul_zero]
    · omega

theorem single_response (s : List (Fin n)) (hk : k ∉ t) (hi : i ∉ r)
    (ok : Off A t u k) (oi : Off (transpose A) r v i) :
    response A r s t u v = A u k * (A i v * minor A (i :: r) (k :: s)) := by
  have outer := sum_single (remaining t) (fun y => A u y * inner A r s v y)
    k (remaining_nodup t) ((mem_remaining t k).mpr hk)
    (fun y hy ne => by rw [ok y ((mem_remaining t y).mp hy) ne, Int.zero_mul])
  have inside : inner A r s v k = A i v * minor A (i :: r) (k :: s) := by
    unfold inner
    refine sum_single _ (fun z => A z v * minor A (z :: r) (k :: s)) i
      (remaining_nodup r) ((mem_remaining r i).mpr hi) ?_
    intro z hz ne
    have e : A z v = 0 := oi z ((mem_remaining r z).mp hz) ne
    rw [e, Int.zero_mul]
  exact outer.trans (congrArg (fun q : Int => A u k * q) inside)

/-- With only four active boundary entries, both zero diagonal responses
force zero cofactors at their respective selected positions. -/
theorem Signals.obstruction (p : Signals A r s t a b)
    (cost : degree A t a + degree A t b + degree (transpose A) r a +
      degree (transpose A) r b ≤ 4)
    (rect : ∀ i l k j, i ∉ r → l ∉ r → k ∉ t → j ∉ t →
      minor A (i :: r) (k :: s) = 0 → minor A (l :: r) (j :: s) = 0 →
      minor A (l :: r) (k :: s) = 0) : False := by
  obtain ⟨ba, cb⟩ := response_pos p.ab
  obtain ⟨bb, ca⟩ := response_pos p.ba
  obtain ⟨k, hk, uk, ok⟩ := unique_entry (A := A) (s := t) (i := a) (by omega)
  obtain ⟨j, hj, uj, oj⟩ := unique_entry (A := A) (s := t) (i := b) (by omega)
  obtain ⟨i, hi, vi, oi⟩ := unique_entry (A := transpose A) (s := r) (i := a) (by omega)
  obtain ⟨l, hl, vl, ol⟩ := unique_entry (A := transpose A) (s := r) (i := b) (by omega)
  have zi : minor A (i :: r) (k :: s) = 0 :=
    cancel_zero (show A i a ≠ 0 from vi)
      (cancel_zero uk ((single_response s hk hi ok oi).symm.trans p.aa))
  have zl : minor A (l :: r) (j :: s) = 0 :=
    cancel_zero (show A l b ≠ 0 from vl)
      (cancel_zero uj ((single_response s hj hl oj ol).symm.trans p.bb))
  apply p.ab
  rw [single_response s hk hl ok ol, rect i l k j hi hl hk hj zi zl,
    Int.mul_zero, Int.mul_zero]

/-! Small cofactors. -/

theorem mark_le (z : Int) : mark z ≤ 1 := by
  by_cases h : z = 0 <;> simp [mark, h]

theorem skip_positive (hj : j ∉ s) (big : 2 ≤ degree A s i) :
    1 ≤ degree A (j :: s) i := by
  rw [degree_step A s i j hj] at big
  have h := mark_le (A i j)
  omega

theorem kept_one (d : List (Fin n)) (size : (remaining d).length = 1) :
    ∃ k, k ∉ d := by
  cases e : remaining d with
  | nil => simp [e] at size
  | cons k ks =>
    exact ⟨k, (mem_remaining d k).mp (by rw [e]; exact List.mem_cons_self ..)⟩

theorem one_col (nr : (remaining r).length = 1) (ns : (remaining s).length = 1)
    (pos : ∀ k, k ∉ s → 1 ≤ degree (transpose A) r k) : minor A r s ≠ 0 := by
  obtain ⟨k, hk⟩ := kept_one s ns
  obtain ⟨i, hi, nz⟩ := entry_of_degree (pos k hk)
  have lr := size_step r i hi
  have ls := size_step s k hk
  have er : remaining (i :: r) = [] := List.length_eq_zero_iff.mp (by omega)
  have es : remaining (k :: s) = [] := List.length_eq_zero_iff.mp (by omega)
  have off : Off A s i k := by
    apply (off_iff A s i k).mpr
    rw [degree, row, es, mass_nil]
  intro z
  have bad := cancel_zero (show A i k ≠ 0 from nz)
    ((minor_single_row A r s i k hi hk off).symm.trans z)
  rw [minor, er, es, empty] at bad
  omega

theorem one_row (nr : (remaining r).length = 1) (ns : (remaining s).length = 1)
    (pos : ∀ i, i ∉ r → 1 ≤ degree A s i) : minor A r s ≠ 0 := by
  intro z
  exact one_col (A := transpose A) ns nr pos ((minor_transpose A r s).symm.trans z)

/-- A two-by-two zero permanent with no empty row or column must be full. -/
theorem two_rows (nr : (remaining r).length = 2) (ns : (remaining s).length = 2)
    (rows : ∀ i, i ∉ r → 1 ≤ degree A s i)
    (cols : ∀ k, k ∉ s → 1 ≤ degree (transpose A) r k)
    (z : minor A r s = 0) : ∀ i, i ∉ r → 2 ≤ degree A s i := by
  intro i hi
  have di := rows i hi
  by_cases low : degree A s i = 1
  · obtain ⟨j, hj, nz, off⟩ := unique_entry low
    have lr := size_step r i hi
    have ls := size_step s j hj
    have vanish := cancel_zero nz ((minor_single_row A r s i j hi hj off).symm.trans z)
    exfalso
    refine one_col (A := A) (r := i :: r) (s := j :: s) (by omega) (by omega) ?_ vanish
    intro k hk
    have ks : k ∉ s := fun bad => hk (List.mem_cons_of_mem _ bad)
    have kj : k ≠ j := fun e => hk (List.mem_cons.mpr (.inl e))
    have pos := cols k ks
    have zero : transpose A k i = 0 := off k ks kj
    rw [degree_step (transpose A) r k i hi, (mark_zero _).mpr zero] at pos
    omega
  · omega

theorem support_two (rows : ∀ i, i ∉ r → 2 ≤ degree A s i) :
    2 * (remaining r).length ≤ support A r s :=
  mass_ge_two (remaining r) (degree A s)
    (fun i hi => rows i ((mem_remaining r i).mp hi))

theorem every_two (rows : ∀ i, i ∉ r → 2 ≤ degree A s i)
    (eq : support A r s = 2 * (remaining r).length) :
    ∀ i, i ∉ r → degree A s i = 2 := by
  intro i hi
  exact mass_eq_two (remaining r) (degree A s)
    (fun k hk => rows k ((mem_remaining r k).mp hk)) eq i ((mem_remaining r i).mpr hi)

/-- In a three-by-three block with every degree equal to two, a single
deletion leaves no empty row or column and at most three positions. -/
theorem Core.dense (p : Core A r s a b)
    (hr : ∀ i, i ∉ r → 2 ≤ degree A s i)
    (hc : ∀ k, k ∉ s → 2 ≤ degree (transpose A) r k) : False := by
  have lo := support_two hr
  have lr := p.nr
  have ls := p.ns
  have cost := p.cost
  have sig := p.all
  obtain ⟨ba, cb⟩ := response_pos sig.ab
  obtain ⟨bb, ca⟩ := response_pos sig.ba
  have size : support A r s = 6 := by omega
  have row2 := every_two hr (by omega)
  have col2 := every_two hc (by rw [← support_transpose A r s]; omega)
  apply sig.obstruction (by omega)
  intro i _ k _ hi _ hk _ zero _
  have lr' := size_step r i hi
  have ls' := size_step s k hk
  have posR : ∀ u, u ∉ i :: r → 1 ≤ degree A (k :: s) u := by
    intro u hu
    exact skip_positive hk (hr u (fun bad => hu (List.mem_cons_of_mem _ bad)))
  have posC : ∀ v, v ∉ k :: s → 1 ≤ degree (transpose A) (i :: r) v := by
    intro v hv
    exact skip_positive hi (hc v (fun bad => hv (List.mem_cons_of_mem _ bad)))
  have full := two_rows (r := i :: r) (s := k :: s) (by omega) (by omega) posR posC zero
  have many := support_two full
  have cut := support_cut A r s i k hi hk
  have di := row2 i hi
  have dk := col2 k hk
  rw [degree_step A s i k hk] at di
  rw [degree_step (transpose A) r k i hi, transpose_apply] at dk
  have small := mark_le (A i k)
  exfalso
  omega

/-- Remove the unique internal entry of row i from the interior only.
The remaining two-by-two block has no empty row or column. -/
theorem Core.after_one (p : Core A r s a b)
    (hi : i ∉ r) (hj : j ∉ s) (nz : A i j ≠ 0) (off : Off A s i j) :
    ∀ l, l ∉ i :: r → 2 ≤ degree A (j :: s) l := by
  have lr := size_step r i hi
  have ls := size_step s j hj
  have nr := p.nr
  have ns := p.ns
  have z := cancel_zero nz ((minor_single_row A r s i j hi hj off).symm.trans p.zero)
  refine two_rows (A := A) (r := i :: r) (s := j :: s) (by omega) (by omega) ?_ ?_ z
  · intro l hl
    by_cases zero : degree A (j :: s) l = 0
    · exact False.elim (p.no_pair hi hl hj off ((off_iff A s l j).mpr zero))
    · omega
  · intro k hk
    have ks : k ∉ s := fun bad => hk (List.mem_cons_of_mem _ bad)
    have kj : k ≠ j := fun e => hk (List.mem_cons.mpr (.inl e))
    have pos := p.dual.positive ks
    have zero : transpose A k i = 0 := off k ks kj
    rw [degree_step (transpose A) r k i hi, (mark_zero _).mpr zero] at pos
    omega

/-- The column j of the interior is invisible to the boundary response.
All the still active zero cofactors must delete the pivot row. -/
theorem Core.thin (p : Core A r s a b) (hi : i ∉ r) (low : degree A s i ≤ 1) :
    False := by
  have pos := p.positive hi
  obtain ⟨j, hj, nz, off⟩ := unique_entry (A := A) (s := s) (i := i) (by omega)
  have zero := cancel_zero nz ((minor_single_row A r s i j hi hj off).symm.trans p.zero)
  have gone : ∀ l, l ∉ r → minor A (l :: r) (j :: s) = 0 := by
    intro l hl
    by_cases e : l = i
    · subst l
      exact zero
    · refine minor_zero_row A (l :: r) (j :: s) i (by simp [Ne.symm e, hi]) ?_
      intro k hk
      exact off k (fun bad => hk (List.mem_cons_of_mem _ bad))
        (fun eq => hk (List.mem_cons.mpr (.inl eq)))
  have sig := p.prune hj gone
  have full := p.after_one hi hj nz off
  have many := support_two full
  have lr := size_step r i hi
  have ls := size_step s j hj
  have nr := p.nr
  have ns := p.ns
  have cost := p.cost
  have paid := p.cols j hj
  have tail := (off_iff A s i j).mp off
  rw [support_col A r s j hj, support_row A r (j :: s) i hi,
    degree_step A s a j hj, degree_step A s b j hj] at cost
  have budget : degree A (j :: s) a + degree A (j :: s) b +
      degree (transpose A) r a + degree (transpose A) r b ≤ 4 := by omega
  have only_i (l k : Fin n) (hl : l ∉ r) (hk : k ∉ j :: s)
      (bad : minor A (l :: r) (k :: s) = 0) : l = i := by
    by_cases e : l = i
    · exact e
    have fresh : l ∉ i :: r := by simp [e, hl]
    have kj : k ≠ j := fun eq => hk (List.mem_cons.mpr (.inl eq))
    have f : minor A (l :: r) (k :: s) =
        A i j * minor A (l :: i :: r) (k :: j :: s) :=
      factor (A := A) hi hj (Or.inl off) [l] [k] (by simp [Ne.symm e]) (by simp [Ne.symm kj])
    have z := cancel_zero nz (f.symm.trans bad)
    have lr' := size_step (i :: r) l fresh
    have ls' := size_step (j :: s) k hk
    exfalso
    refine one_row (A := A) (r := l :: i :: r) (s := k :: j :: s)
      (by omega) (by omega) ?_ z
    intro u hu
    exact skip_positive hk (full u (fun mem => hu (List.mem_cons_of_mem _ mem)))
  apply sig.obstruction budget
  intro x y k l hx hy hk hl xk yl
  have xe := only_i x k hx hk xk
  have ye := only_i y l hy hl yl
  rw [ye, ← xe]
  exact xk

theorem Core.impossible (p : Core A r s a b) : False := by
  by_cases h : ∃ i, i ∉ r ∧ degree A s i ≤ 1
  · obtain ⟨i, hi, low⟩ := h
    exact p.thin hi low
  by_cases g : ∃ j, j ∉ s ∧ degree (transpose A) r j ≤ 1
  · obtain ⟨j, hj, low⟩ := g
    exact p.dual.thin hj low
  apply p.dense
  · intro i hi
    have ne : ¬ degree A s i ≤ 1 := fun low => h ⟨i, hi, low⟩
    omega
  · intro j hj
    have ne : ¬ degree (transpose A) r j ≤ 1 := fun low => g ⟨j, hj, low⟩
    omega

/-- The order-five contradiction only uses CrossOn and the two ambient
minimum-degree assumptions. The full permanent need not vanish here. -/
theorem eleven {c : Int} (p : CrossOn A r s a b c) (nr : (remaining r).length = 5)
    (hr : Thick A r s a b) (hc : Thick (transpose A) s r a b) :
    11 ≤ support A r s := by
  by_cases small : support A r s ≤ 10
  · exact False.elim (of_cross p nr hr hc small).impossible
  · omega

theorem no_five_ten (A : Matrix n n) (a b : Fin n) : Seven.NoFiveTen A a b := by
  intro dr dc c p size hr hc eq
  have lb := eleven p.toCrossOn size hr hc
  omega

theorem core_of_four (base : Seven.ThroughFour A a b) : CoreBound A a b :=
  Seven.core_of_four_five base (no_five_ten A a b)

theorem lower_of_four {c : Int} (p : Port A a b c) (base : Seven.ThroughFour A a b) :
    n + 6 ≤ nonzeroCount A :=
  lower_of_core p (core_of_four base)

end PortPermanent.Peel.Five
end
