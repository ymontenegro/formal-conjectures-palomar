/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import ThomasWollan.Dense

/-!
# Theorem 1.5 of Thomas–Wollan

`dense8 k : DenseProp 8 k V`: a nonempty vertex set `U` on which `H` has minimum degree at least
`8k`, with `|U| ≤ 16k`, contains a set `U'` with `|U'| ≥ 2k` such that `(H[U'], Z)` is linked for
every `Z ⊆ U'` with `|Z| ≤ 2k`.

The proof is the paper's (Section 3): if `(H[U], Z)` is not linked for some `Z` and some pairs,
take a system of disjoint paths of length at most seven joining some of the pairs, with the
maximum number of paths and then the minimum total length; a vertex outside the system has at
most three neighbours on each path (`IsPathL.shortcut`), the sets `S`, `T` of vertices at distance
at most two from the neighbours of an unjoined pair `s_j`, `t_j` partition the rest, and the
smaller of `S`, `T` satisfies Lemma 3.1.
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical

/-- A vertex outside a path with at least four neighbours on it yields a shorter path between the
same ends through that vertex. -/
theorem IsPathL.shortcut {G : SimpleGraph V} {a b v : V} {l : List V} (h : IsPathL G a b l)
    (hv : v ∉ l) (h4 : 4 ≤ (l.toFinset.filter (G.Adj v)).card) :
    ∃ l', IsPathL G a b l' ∧ l'.length < l.length ∧ ∀ x ∈ l', x ∈ l ∨ x = v := by
  have hex : ∃ x ∈ l, G.Adj v x := by
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (l.toFinset.filter (G.Adj v)).card)
    rw [mem_filter, List.mem_toFinset] at hx
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨l₁, x, r, e, hx, h1⟩ := exists_first (G.Adj v) l hex
  have hr : ∃ y ∈ r, G.Adj v y := by
    by_contra hno
    push_neg at hno
    have hsub : l.toFinset.filter (G.Adj v) ⊆ {x} := by
      intro y hy
      rw [mem_filter, List.mem_toFinset, e] at hy
      rw [mem_singleton]
      rcases List.mem_append.1 hy.1 with h' | h'
      · exact absurd hy.2 (h1 y h')
      · rcases List.mem_cons.1 h' with h'' | h''
        · exact h''
        · exact absurd hy.2 (hno y h'')
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  obtain ⟨m, y, l₂, e', hy, h2⟩ := exists_last (G.Adj v) r hr
  rw [e'] at e
  have hsub : l.toFinset.filter (G.Adj v) ⊆ insert x (insert y m.toFinset) := by
    intro z hz
    rw [mem_filter, List.mem_toFinset, e] at hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz.1 with h' | h' | h' | h' | h'
    · exact absurd hz.2 (h1 z h')
    · rw [h']; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.2 h'))
    · rw [h']; exact mem_insert_of_mem (mem_insert_self _ _)
    · exact absurd hz.2 (h2 z h')
  have hm2 : 2 ≤ m.length := by
    have := card_le_card hsub
    have h3 := card_insert_le x (insert y m.toFinset)
    have h4' := card_insert_le y m.toFinset
    have h5 := List.toFinset_card_le m
    omega
  subst e
  have hnd := h.nodup
  rw [List.nodup_append] at hnd
  obtain ⟨-, hnd2, hnd3⟩ := hnd
  rw [List.nodup_cons] at hnd2
  have hxy : x ≠ y := fun hxy => hnd2.1 (by rw [hxy]; simp)
  have hxl₂ : x ∉ l₂ := fun h' => hnd2.1 (by simp [h'])
  have hvx : v ≠ x := fun h' => hv (by rw [h']; simp)
  have hvy : v ∉ y :: l₂ := fun h' => hv (by simp at h' ⊢; tauto)
  have hp1 := h.split.1
  have e2 : l₁ ++ x :: (m ++ y :: l₂) = (l₁ ++ x :: m) ++ y :: l₂ := by simp
  rw [e2] at h
  have hp2 := h.split.2
  have hmid : IsPathL G x y [x, v, y] := by
    refine IsPathL.cons (IsPathL.edge hy) hx.symm ?_
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false, not_or]
    exact ⟨fun h' => hvx h'.symm, hxy⟩
  have hq1 : IsPathL G x b ([x, v] ++ y :: l₂) := by
    refine IsPathL.glue' (l₁ := [x, v]) (by simpa using hmid) hp2 ?_
    intro z hz
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl
    · simp only [List.mem_cons, not_or]; exact ⟨hxy, hxl₂⟩
    · exact hvy
  have hq2 : IsPathL G a b (l₁ ++ x :: (v :: y :: l₂)) := by
    refine IsPathL.glue' hp1 (by simpa using hq1) ?_
    intro z hz hz'
    simp only [List.mem_cons] at hz'
    rcases hz' with h' | h' | h' | h'
    · exact hnd3 z hz z (by rw [h']; simp) rfl
    · exact hv (by rw [← h']; simp [hz])
    · exact hnd3 z hz z (by rw [h']; simp) rfl
    · exact hnd3 z hz z (by simp [h']) rfl
  refine ⟨_, hq2, by simp; omega, ?_⟩
  intro z hz
  simp only [List.mem_append, List.mem_cons] at hz
  rcases hz with h' | rfl | rfl | rfl | h'
  · left; simp [h']
  · left; simp
  · right; rfl
  · left; simp
  · left; simp [h']


/-- Vertices of `R` reachable from a neighbour (in `R`) of `c` by a walk of length at most two
inside `R`. -/
noncomputable def reach2 (G0 : SimpleGraph V) (R : Finset V) (c : V) : Finset V :=
  R.filter fun v => ∃ x ∈ R, G0.Adj c x ∧
    ∃ p : G0.Walk x v, p.length ≤ 2 ∧ ∀ y ∈ p.support, y ∈ R

theorem arith_sys {a M S q : ℕ} (ha : 1 ≤ a) (hq : q < M) :
    (a - 1) * M + (S + q) < a * M + S := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel, add_mul, one_mul]
  omega

/-- The core of Theorem 1.5. -/
theorem dense8_aux {H : SimpleGraph V} {U : Finset V} {k : ℕ}
    (hdeg : ∀ u ∈ U, 8 * k ≤ (nb H u ∩ U).card) (hUcard : U.card ≤ 2 * (8 * k))
    {Z : Finset V} (hZU : Z ⊆ U) (hZk : Z.card ≤ 2 * k)
    {n : ℕ} {I : Finset (Fin n)} {s t : Fin n → V} (hXI : ∀ i ∈ I, s i ∈ Z ∧ t i ∈ Z)
    (hD : Dist I s t) (hnoP : ∀ P, ¬ IsLinkage (rs H U) Z I s t P) :
    ∃ U' ⊆ U, 2 * k ≤ U'.card ∧ ∀ Z' ⊆ U', Z'.card ≤ 2 * k → LinkedL (rs H U') Z' := by
  set G0 := rs H U with hG0
  have hIk : I.card ≤ k := by have := two_card_le hD hXI; omega
  set M := 8 * I.card + 1 with hM
  let Sys : Finset (Fin n) → (Fin n → List V) → Prop := fun J P =>
    J ⊆ I ∧ IsLinkage G0 Z J s t P ∧ ∀ i ∈ J, (P i).length ≤ 8
  let μ : Finset (Fin n) → (Fin n → List V) → ℕ := fun J P =>
    (I.card - J.card) * M + ∑ i ∈ J, (P i).length
  have hex : ∃ m, ∃ J P, Sys J P ∧ μ J P = m :=
    ⟨_, ∅, fun _ => [], ⟨empty_subset _, IsLinkage.empty _ _ _ _ _, by simp⟩, rfl⟩
  obtain ⟨J, P, hsys, hμ⟩ := Nat.find_spec hex
  have hopt : ∀ J' P', Sys J' P' → μ J P ≤ μ J' P' := fun J' P' h => by
    rw [hμ]; exact Nat.find_min' hex ⟨J', P', h, rfl⟩
  obtain ⟨hJI, hlink, hlen⟩ := hsys
  have hDJ : Dist J s t := fun i hi i' hi' => hD i (hJI hi) i' (hJI hi')
  have hJne : ¬ I ⊆ J := by
    intro hIJ
    have he : J = I := subset_antisymm hJI hIJ
    rw [he] at hlink
    exact hnoP P hlink
  obtain ⟨j, hjI, hjJ⟩ := not_subset.1 hJne
  have hJlt : J.card < I.card := card_lt_card (ssubset_of_subset_of_ne hJI (fun h => hjJ (h ▸ hjI)))
  set B := J.biUnion fun i => (P i).toFinset with hB
  set L := Z ∪ B with hL
  set R := U \ L with hR
  have hPU : ∀ i ∈ J, ∀ x ∈ P i, x ∈ U := fun i hi =>
    (hlink.path i hi).mem_of_rs (hZU (hXI i (hJI hi)).1)
  have hmemB : ∀ x, x ∈ B ↔ ∃ i ∈ J, x ∈ P i := by
    intro x; simp [hB]
  have hRU : R ⊆ U := sdiff_subset
  have hRL : ∀ x ∈ R, x ∉ L := fun x hx => (mem_sdiff.1 hx).2
  have hRZ : ∀ x ∈ R, x ∉ Z := fun x hx h => hRL x hx (mem_union_left _ h)
  have hRB : ∀ x ∈ R, ∀ i ∈ J, x ∉ P i := fun x hx i hi h =>
    hRL x hx (mem_union_right _ ((hmemB x).2 ⟨i, hi, h⟩))
  have hLU : L ⊆ U := union_subset hZU (fun x hx => by
    obtain ⟨i, hi, hxi⟩ := (hmemB x).1 hx
    exact hPU i hi x hxi)
  have hRcard : R.card + Z.card ≤ 2 * (8 * k) := by
    have h1 : R.card = U.card - L.card := card_sdiff_of_subset hLU
    have h2 : Z.card ≤ L.card := card_le_card subset_union_left
    have h3 : L.card ≤ U.card := card_le_card hLU
    omega
  -- (K1) the ends of the paths are `2|J|` vertices of `Z`
  have hZB : (Z \ B).card + 2 * J.card ≤ Z.card := by
    have h1 := card_image_pairs hDJ
    have hsub : J.image s ∪ J.image t ⊆ Z ∩ B := by
      intro x hx
      rcases mem_union.1 hx with hx | hx <;> rw [mem_image] at hx <;> obtain ⟨i, hi, rfl⟩ := hx
      · exact mem_inter.2 ⟨(hXI i (hJI hi)).1, (hmemB _).2 ⟨i, hi, (hlink.path i hi).head_mem⟩⟩
      · exact mem_inter.2 ⟨(hXI i (hJI hi)).2, (hmemB _).2 ⟨i, hi, (hlink.path i hi).last_mem⟩⟩
    have h2 := card_le_card hsub
    have h3 := card_sdiff_add_card_inter Z B
    omega
  -- (K2) size of `L`
  have h6 : ∀ i ∈ J, ((P i).toFinset \ Z).card ≤ 6 := by
    intro i hi
    have hst : ({s i, t i} : Finset V) ⊆ (P i).toFinset ∩ Z := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.2 ⟨List.mem_toFinset.2 (hlink.path i hi).head_mem, (hXI i (hJI hi)).1⟩
      · exact mem_inter.2 ⟨List.mem_toFinset.2 (hlink.path i hi).last_mem, (hXI i (hJI hi)).2⟩
    have h2 := card_le_card hst
    rw [card_pair (hDJ i hi i hi).1] at h2
    have h3 := card_sdiff_add_card_inter (P i).toFinset Z
    have h4 := List.toFinset_card_le (P i)
    have h5 := hlen i hi
    omega
  have hLcard : L.card ≤ Z.card + 6 * J.card := by
    have h1 : (B \ Z).card ≤ 6 * J.card := by
      have hsub : B \ Z ⊆ J.biUnion fun i => (P i).toFinset \ Z := by
        intro x hx
        rw [mem_sdiff, hmemB] at hx
        obtain ⟨⟨i, hi, hxi⟩, hxZ⟩ := hx
        exact mem_biUnion.2 ⟨i, hi, mem_sdiff.2 ⟨List.mem_toFinset.2 hxi, hxZ⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ i ∈ J, ((P i).toFinset \ Z).card ≤ ∑ _i ∈ J, 6 := sum_le_sum h6
        _ = 6 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : L.card ≤ Z.card + (B \ Z).card := by
      rw [hL, ← union_sdiff_self_eq_union]
      exact card_union_le _ _
    omega
  -- (K3) a vertex of `R` has at most three neighbours on each path
  have h3nb : ∀ v ∈ R, ∀ i ∈ J, ((P i).toFinset.filter (G0.Adj v)).card ≤ 3 := by
    intro v hv i hi
    by_contra hlt
    push_neg at hlt
    obtain ⟨Q, hQ, hQlen, hQsub⟩ := (hlink.path i hi).shortcut (hRB v hv i hi)
      (by convert Nat.succ_le_of_lt hlt)
    have hsubU : ∀ c ∈ J, ∀ x ∈ Function.update P i Q c, x ∈ P c ∨ (c = i ∧ x = v) := by
      intro c hc x hx
      by_cases h : c = i
      · rw [h, Function.update_self] at hx
        rcases hQsub x hx with h' | h'
        · left; rw [h]; exact h'
        · exact Or.inr ⟨h, h'⟩
      · rw [Function.update_of_ne h] at hx
        exact Or.inl hx
    have hsys' : Sys J (Function.update P i Q) := by
      refine ⟨hJI, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro c hc
        by_cases h : c = i
        · rw [h, Function.update_self]; exact hQ
        · rw [Function.update_of_ne h]; exact hlink.path c hc
      · intro c hc x hx hxZ
        rcases hsubU c hc x hx with h' | ⟨-, h'⟩
        · exact hlink.avoid c hc x h' hxZ
        · exact absurd (h' ▸ hxZ) (hRZ v hv)
      · intro a ha b hb hab x hx hx'
        rcases hsubU a ha x hx with h1 | ⟨h1, h1'⟩ <;>
          rcases hsubU b hb x hx' with h2 | ⟨h2, h2'⟩
        · exact hlink.disj a ha b hb hab x h1 h2
        · exact hRB v hv a ha (h2' ▸ h1)
        · exact hRB v hv b hb (h1' ▸ h2)
        · exact hab (h1.trans h2.symm)
      · intro c hc
        by_cases h : c = i
        · rw [h, Function.update_self]; have := hlen i hi; omega
        · rw [Function.update_of_ne h]; exact hlen c hc
    have hlt' : μ J (Function.update P i Q) < μ J P := by
      simp only [μ]
      have : ∑ x ∈ J, (Function.update P i Q x).length < ∑ x ∈ J, (P x).length := by
        apply sum_lt_sum
        · intro x hx
          by_cases h : x = i
          · rw [h, Function.update_self]; exact hQlen.le
          · rw [Function.update_of_ne h]
        · exact ⟨i, hi, by rw [Function.update_self]; exact hQlen⟩
      omega
    exact absurd (hopt _ _ hsys') (not_le.2 hlt')
  -- (K4) neighbours in `R`
  have hnbR : ∀ x ∈ R, 8 * k ≤ (nb H x ∩ R).card + Z.card + J.card := by
    intro x hx
    have hxU := hRU hx
    have h1 := hdeg x hxU
    have hsub : nb H x ∩ U ⊆ (nb H x ∩ R) ∪ (nb H x ∩ L) := by
      intro y hy
      rw [mem_inter] at hy
      by_cases hyL : y ∈ L
      · exact mem_union_right _ (mem_inter.2 ⟨hy.1, hyL⟩)
      · exact mem_union_left _ (mem_inter.2 ⟨hy.1, mem_sdiff.2 ⟨hy.2, hyL⟩⟩)
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    have hsubL : nb H x ∩ L ⊆
        (Z \ B) ∪ J.biUnion (fun i => (P i).toFinset.filter (G0.Adj x)) := by
      intro y hy
      rw [mem_inter, mem_nb] at hy
      by_cases hyB : y ∈ B
      · obtain ⟨i, hi, hyi⟩ := (hmemB y).1 hyB
        exact mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_filter.2
          ⟨List.mem_toFinset.2 hyi, hy.1, hxU, hPU i hi y hyi⟩⟩)
      · rcases mem_union.1 hy.2 with hyZ | hyB'
        · exact mem_union_left _ (mem_sdiff.2 ⟨hyZ, hyB⟩)
        · exact absurd hyB' hyB
    have h3 : (nb H x ∩ L).card ≤ (Z \ B).card + 3 * J.card := by
      refine (card_le_card hsubL).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
      refine card_biUnion_le.trans ?_
      calc ∑ i ∈ J, ((P i).toFinset.filter (G0.Adj x)).card ≤ ∑ _i ∈ J, 3 :=
            sum_le_sum fun i hi => h3nb x hx i hi
        _ = 3 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  -- (K5) vertices of `U` have neighbours in `R`
  have hnbrR : ∀ c ∈ U, ∃ x ∈ R, G0.Adj c x := by
    intro c hc
    by_contra hno
    push_neg at hno
    have hsub : nb H c ∩ U ⊆ L := by
      intro y hy
      rw [mem_inter, mem_nb] at hy
      by_contra hyL
      exact hno y (mem_sdiff.2 ⟨hy.2, hyL⟩) ⟨hy.1, hc, hy.2⟩
    have := card_le_card hsub
    have := hdeg c hc
    omega
  have hsj := hZU (hXI j hjI).1
  have htj := hZU (hXI j hjI).2
  set S := reach2 G0 R (s j) with hS
  set T := reach2 G0 R (t j) with hT
  -- (K7) no contact between `S` and `T`
  have hcontact : ∀ v ∈ S, ∀ v' ∈ T, v = v' ∨ G0.Adj v v' → False := by
    intro v hv v' hv' hvv'
    simp only [hS, hT, reach2, mem_filter] at hv hv'
    obtain ⟨-, x, hxR, hsx, p₁, hp₁, hp₁R⟩ := hv
    obtain ⟨-, y, hyR, hty, p₂, hp₂, hp₂R⟩ := hv'
    obtain ⟨W, hWlen, hWsupp⟩ : ∃ W : G0.Walk (s j) (t j), W.length ≤ 7 ∧
        ∀ z ∈ W.support, z = s j ∨ z = t j ∨ z ∈ R := by
      rcases hvv' with rfl | hadj
      · refine ⟨(Walk.cons hsx p₁).append (p₂.reverse.concat hty.symm), ?_, ?_⟩
        · simp only [Walk.length_append, Walk.length_cons, Walk.length_concat,
            Walk.length_reverse]
          omega
        · intro z hz
          by_contra hcon
          push_neg at hcon
          obtain ⟨h1, h2, h3⟩ := hcon
          have e1 : z ∉ p₁.support := fun h => h3 (hp₁R z h)
          have e2 : z ∉ p₂.support := fun h => h3 (hp₂R z h)
          simp [Walk.mem_support_append_iff, Walk.support_concat, h1, h2, e1, e2] at hz
      · refine ⟨(Walk.cons hsx p₁).append (Walk.cons hadj (p₂.reverse.concat hty.symm)), ?_, ?_⟩
        · simp only [Walk.length_append, Walk.length_cons, Walk.length_concat,
            Walk.length_reverse]
          omega
        · intro z hz
          by_contra hcon
          push_neg at hcon
          obtain ⟨h1, h2, h3⟩ := hcon
          have e1 : z ∉ p₁.support := fun h => h3 (hp₁R z h)
          have e2 : z ∉ p₂.support := fun h => h3 (hp₂R z h)
          have e3 : z ≠ v := fun h => e1 (h ▸ p₁.end_mem_support)
          have e4 : z ≠ v' := fun h => e2 (h ▸ p₂.end_mem_support)
          simp [Walk.mem_support_append_iff, Walk.support_concat, h1, h2, e1, e2, e3, e4] at hz
    obtain ⟨Q, hQ, hQsub, hQlen⟩ := IsPathL.exists_of_walk W
    have hQZ : ∀ x ∈ Q, x ∈ Z → x = s j ∨ x = t j := by
      intro x hx hxZ
      rcases hWsupp x (hQsub x hx) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hxZ (hRZ x h)
    have hQP : ∀ i ∈ J, ∀ x ∈ Q, x ∉ P i := by
      intro i hi x hx hxi
      have hij : j ≠ i := fun e => hjJ (e ▸ hi)
      rcases hWsupp x (hQsub x hx) with h | h | h
      · rcases hlink.avoid i hi x hxi (h ▸ (hXI j hjI).1) with h' | h'
        · exact ((hD j hjI i (hJI hi)).2 hij).1 (h.symm.trans h')
        · exact (hD j hjI i (hJI hi)).1 (h.symm.trans h')
      · rcases hlink.avoid i hi x hxi (h ▸ (hXI j hjI).2) with h' | h'
        · exact (hD i (hJI hi) j hjI).1 (h'.symm.trans h)
        · exact ((hD j hjI i (hJI hi)).2 hij).2 (h.symm.trans h')
      · exact hRB x h i hi hxi
    have hsubU : ∀ c ∈ insert j J, ∀ x ∈ Function.update P j Q c,
        (c ∈ J ∧ x ∈ P c) ∨ (c = j ∧ x ∈ Q) := by
      intro c hc x hx
      by_cases h : c = j
      · rw [h, Function.update_self] at hx
        exact Or.inr ⟨h, hx⟩
      · rw [Function.update_of_ne h] at hx
        exact Or.inl ⟨(mem_insert.1 hc).resolve_left h, hx⟩
    have hsys' : Sys (insert j J) (Function.update P j Q) := by
      refine ⟨insert_subset hjI hJI, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro c hc
        by_cases h : c = j
        · rw [h, Function.update_self]; exact hQ
        · rw [Function.update_of_ne h]
          exact hlink.path c ((mem_insert.1 hc).resolve_left h)
      · intro c hc x hx hxZ
        rcases hsubU c hc x hx with ⟨hc', h'⟩ | ⟨rfl, h'⟩
        · exact hlink.avoid c hc' x h' hxZ
        · exact hQZ x h' hxZ
      · intro a ha b hb hab x hx hx'
        rcases hsubU a ha x hx with ⟨ha', h1⟩ | ⟨ha', h1⟩ <;>
          rcases hsubU b hb x hx' with ⟨hb', h2⟩ | ⟨hb', h2⟩
        · exact hlink.disj a ha' b hb' hab x h1 h2
        · exact hQP a ha' x h2 h1
        · exact hQP b hb' x h1 h2
        · exact hab (ha'.trans hb'.symm)
      · intro c hc
        by_cases h : c = j
        · rw [h, Function.update_self]; omega
        · rw [Function.update_of_ne h]; exact hlen c ((mem_insert.1 hc).resolve_left h)
    have hlt' : μ (insert j J) (Function.update P j Q) < μ J P := by
      simp only [μ]
      rw [sum_insert hjJ, Function.update_self, card_insert_of_notMem hjJ]
      have hs : ∑ x ∈ J, (Function.update P j Q x).length = ∑ x ∈ J, (P x).length :=
        sum_congr rfl fun x hx => by
          rw [Function.update_of_ne (fun h => hjJ (by rw [← h]; exact hx))]
      rw [hs, add_comm (Q.length)]
      have e : I.card - (J.card + 1) = (I.card - J.card) - 1 := by omega
      rw [e]
      exact arith_sys (by omega) (by omega)
    exact absurd (hopt _ _ hsys') (not_le.2 hlt')
  -- (K8) `R = S ∪ T`
  obtain ⟨x0, hx0R, hsx0⟩ := hnbrR (s j) hsj
  obtain ⟨y0, hy0R, hty0⟩ := hnbrR (t j) htj
  have hreach1 : ∀ c x z, x ∈ R → G0.Adj c x → z ∈ R → H.Adj x z → z ∈ reach2 G0 R c := by
    intro c x z hx hcx hz hxz
    simp only [reach2, mem_filter]
    refine ⟨hz, x, hx, hcx, Walk.cons ⟨hxz, hRU hx, hRU hz⟩ Walk.nil, by simp, ?_⟩
    intro y hy
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hx
    · exact hz
  have hreach2 : ∀ c x m z, x ∈ R → G0.Adj c x → m ∈ R → H.Adj x m → z ∈ R → H.Adj m z →
      z ∈ reach2 G0 R c := by
    intro c x m z hx hcx hm hxm hz hmz
    simp only [reach2, mem_filter]
    refine ⟨hz, x, hx, hcx, Walk.cons ⟨hxm, hRU hx, hRU hm⟩ (Walk.cons ⟨hmz, hRU hm, hRU hz⟩
      Walk.nil), by simp, ?_⟩
    intro y hy
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hx
    · exact hm
    · exact hz
  have hNS : nb H x0 ∩ R ⊆ S := fun z hz => by
    rw [mem_inter, mem_nb] at hz
    exact hreach1 _ _ _ hx0R hsx0 hz.2 hz.1
  have hNT : nb H y0 ∩ R ⊆ T := fun z hz => by
    rw [mem_inter, mem_nb] at hz
    exact hreach1 _ _ _ hy0R hty0 hz.2 hz.1
  have hJk : J.card + 1 ≤ k := by omega
  have hRST : ∀ v ∈ R, v ∈ S ∨ v ∈ T := by
    intro v hv
    by_contra hno
    push_neg at hno
    have hd1 : Disjoint (nb H v ∩ R) (nb H x0 ∩ R) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      rw [mem_inter, mem_nb] at hz hz'
      exact hno.1 (hreach2 _ _ _ _ hx0R hsx0 hz'.2 hz'.1 hv hz.1.symm)
    have hd2 : Disjoint (nb H v ∩ R) (nb H y0 ∩ R) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      rw [mem_inter, mem_nb] at hz hz'
      exact hno.2 (hreach2 _ _ _ _ hy0R hty0 hz'.2 hz'.1 hv hz.1.symm)
    have hd3 : Disjoint (nb H x0 ∩ R) (nb H y0 ∩ R) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      exact hcontact z (hNS hz) z (hNT hz') (Or.inl rfl)
    have hsub : (nb H v ∩ R) ∪ (nb H x0 ∩ R) ∪ (nb H y0 ∩ R) ⊆ R := by
      intro z hz
      simp only [mem_union, mem_inter] at hz
      rcases hz with (h | h) | h <;> exact h.2
    have hc := card_le_card hsub
    rw [card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd2, hd3⟩),
      card_union_of_disjoint hd1] at hc
    have h1 := hnbR v hv
    have h2 := hnbR x0 hx0R
    have h3 := hnbR y0 hy0R
    omega
  -- (K9) the smaller of `S`, `T`
  have hSR : S ⊆ R := by
    intro x hx
    simp only [hS, reach2, mem_filter] at hx
    exact hx.1
  have hTR : T ⊆ R := by
    intro x hx
    simp only [hT, reach2, mem_filter] at hx
    exact hx.1
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hcontact v hv v hv' (Or.inl rfl)
  have hSTcard : S.card + T.card = R.card := by
    rw [← card_union_of_disjoint hST]
    congr 1
    exact subset_antisymm (union_subset hSR hTR)
      (fun v hv => (hRST v hv).elim (mem_union_left _) (mem_union_right _))
  have hSclosed : ∀ v ∈ S, nb H v ∩ R ⊆ S := by
    intro v hv z hz
    rw [mem_inter, mem_nb] at hz
    rcases hRST z hz.2 with h | h
    · exact h
    · exact (hcontact v hv z h (Or.inr ⟨hz.1, hRU (hSR hv), hRU hz.2⟩)).elim
  have hTclosed : ∀ v ∈ T, nb H v ∩ R ⊆ T := by
    intro v hv z hz
    rw [mem_inter, mem_nb] at hz
    rcases hRST z hz.2 with h | h
    · exact (hcontact z h v hv (Or.inr ⟨hz.1.symm, hRU hz.2, hRU (hTR hv)⟩)).elim
    · exact h
  have key : ∀ U' : Finset V, U' ⊆ R → 2 * U'.card ≤ R.card → (∀ v ∈ U', nb H v ∩ R ⊆ U') →
      U'.Nonempty →
      ∃ U'' ⊆ U, 2 * k ≤ U''.card ∧ ∀ Z' ⊆ U'', Z'.card ≤ 2 * k → LinkedL (rs H U'') Z' := by
    intro U' hU'R hU'c hcl hne
    have hdegU' : ∀ v ∈ U', 8 * k ≤ (nb H v ∩ U').card + Z.card + J.card := by
      intro v hv
      have := hnbR v (hU'R hv)
      have hsub : nb H v ∩ R ⊆ nb H v ∩ U' := fun z hz =>
        mem_inter.2 ⟨(mem_inter.1 hz).1, hcl v hv hz⟩
      have := card_le_card hsub
      omega
    refine ⟨U', hU'R.trans hRU, ?_, linkedL_of_minDeg (fun v hv => ?_)⟩
    · obtain ⟨v, hv⟩ := hne
      have h1 := hdegU' v hv
      have hsub : insert v (nb H v ∩ U') ⊆ U' := insert_subset hv inter_subset_right
      have h2 := card_le_card hsub
      rw [card_insert_of_notMem (by simp [mem_nb])] at h2
      omega
    · have h1 := hdegU' v hv
      omega
  have hx0S : x0 ∈ S := by
    simp only [hS, reach2, mem_filter]
    exact ⟨hx0R, x0, hx0R, hsx0, Walk.nil, by simp, by simp [hx0R]⟩
  have hy0T : y0 ∈ T := by
    simp only [hT, reach2, mem_filter]
    exact ⟨hy0R, y0, hy0R, hty0, Walk.nil, by simp, by simp [hy0R]⟩
  by_cases hle : S.card ≤ T.card
  · exact key S hSR (by omega) hSclosed ⟨x0, hx0S⟩
  · exact key T hTR (by omega) hTclosed ⟨y0, hy0T⟩

/-- **Theorem 1.5** (strong form): `DenseProp 8 k`. -/
theorem dense8 (k : ℕ) : DenseProp 8 k V := by
  intro H U hUne hdeg hUcard
  by_cases hk : k = 0
  · subst hk
    refine ⟨∅, empty_subset _, le_refl _, fun Z hZ _ => ?_⟩
    rw [subset_empty.1 hZ]
    exact linkedL_of_card_le_one _ (by simp)
  by_cases hall : ∀ Z ⊆ U, Z.card ≤ 2 * k → LinkedL (rs H U) Z
  · refine ⟨U, subset_rfl, ?_, hall⟩
    obtain ⟨u, hu⟩ := hUne
    have h1 := hdeg u hu
    have hsub : insert u (nb H u ∩ U) ⊆ U := insert_subset hu inter_subset_right
    have h2 := card_le_card hsub
    rw [card_insert_of_notMem (by simp [mem_nb])] at h2
    omega
  push_neg at hall
  obtain ⟨Z, hZU, hZk, hbad⟩ := hall
  unfold LinkedL at hbad
  push_neg at hbad
  obtain ⟨n, I, s, t, hXI, hD, hnoP⟩ := hbad
  exact dense8_aux hdeg hUcard hZU hZk hXI hD hnoP

end ThomasWollan
