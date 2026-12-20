/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import MengerHamilton.Hamiltonian
public import ThomasWollan.Dense8

/-!
# Main results of Thomas–Wollan (constant 8)

* `isLinkedSet_of_isMassed` — Theorem 1.1 with `5k` replaced by `8k`: if `|X| ≤ 2k` and `(G, X)`
  is `8k`-massed then `(G, X)` is linked.
* `isLinkedSet_of_connected` — if `G` is `2k`-connected with at least `8k|V|` edges, then `(G, Z)`
  is linked for every `Z` with `|Z| ≤ 2k`.
* `isKLinked_of_connected_of_edges` — Corollary 1.2 with `5k` replaced by `8k`.
* `isKLinked_of_connected` — Corollary 1.3 with `10k` replaced by `16k`.
* `isLinkedPairs_of_connected` — the same in the Delcourt–Postle form of linkedness.
* `isKLinked_of_minDegree` — Lemma 3.1.
* `exists_isKLinked_induce` — Theorem 1.5.

`k`-connectivity is `Hamiltonicity.IsKConnected` of the registered entry
PALOMAR-2026-10-15-000020 (jtraverso/menger-hamiltonian).
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 1.1** (with `5k` replaced by `8k`). -/
theorem isLinkedSet_of_isMassed (k : ℕ) (G : SimpleGraph V) (X : Finset V) (hX : X.card ≤ 2 * k)
    (h : IsMassed G X (8 * k)) : IsLinkedSet G X :=
  isLinkedSet_of_linkedL (linkedL_main 8 k (by norm_num) (dense8 k) G univ X
    (fun _ _ _ => mem_univ _) (subset_univ _) hX h)

open Classical in
theorem card_nb_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (nb G v).card = G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  unfold nb
  congr 1
  ext w
  simp

open Classical in
theorem ncard_edgeSet_eq (G : SimpleGraph V) : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

open Classical in
theorem ncard_edgeSet_le_rho_add (G : SimpleGraph V) (Z : Finset V) :
    G.edgeSet.ncard ≤ rho G (univ \ Z) + Z.card * Z.card := by
  rw [ncard_edgeSet_eq, rho_eq]
  calc G.edgeFinset.card ≤ (Ed G (univ \ Z) ∪ (Z ×ˢ Z).image (fun p => s(p.1, p.2))).card := by
        apply card_le_card
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          by_cases ha : a ∈ Z
          · by_cases hb : b ∈ Z
            · exact mem_union_right _ (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩)
            · exact mem_union_left _ (mk_mem_Ed.2 ⟨he, Or.inr (by simp [hb])⟩)
          · exact mem_union_left _ (mk_mem_Ed.2 ⟨he, Or.inl (by simp [ha])⟩)
    _ ≤ (Ed G (univ \ Z)).card + Z.card * Z.card := by
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        exact card_image_le.trans (by rw [card_product])

/-- In a `2k`-connected graph with at least `8k|V|` edges, `(G, Z)` is `8k`-massed for every `Z`
with `1 ≤ |Z| ≤ 2k`. -/
theorem isMassed_of_connected {G : SimpleGraph V} {k : ℕ}
    (hc : Hamiltonicity.IsKConnected G (2 * k)) (he : 8 * k * Fintype.card V ≤ G.edgeSet.ncard)
    {Z : Finset V} (hZ : Z.card ≤ 2 * k) (hZ1 : 1 ≤ Z.card) : IsMassed G Z (8 * k) := by
  refine ⟨?_, ?_⟩
  · have h1 := ncard_edgeSet_le_rho_add G Z
    rw [card_univ_diff]
    have hzn : Z.card ≤ Fintype.card V := card_le_univ Z
    obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N + Z.card := ⟨Fintype.card V - Z.card, by omega⟩
    rw [hN, Nat.add_sub_cancel]
    rw [hN] at he
    have h2 : Z.card * Z.card ≤ 2 * k * Z.card := Nat.mul_le_mul_right _ hZ
    have h3 : 0 < k * Z.card := Nat.mul_pos (by omega) (by omega)
    have e1 : 8 * k * (N + Z.card) = 8 * (k * N) + 8 * (k * Z.card) := by ring
    have e2 : 2 * k * Z.card = 2 * (k * Z.card) := by ring
    have e3 : 8 * k * N = 8 * (k * N) := by ring
    rw [e1] at he
    rw [e2] at h2
    rw [e3]
    generalize k * N = a at *
    generalize k * Z.card = b at *
    generalize Z.card * Z.card = c at *
    omega
  · intro A B hAB hsep hZA hord
    have hBA : B \ A = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨a, haZ, haB⟩ : ∃ a ∈ Z, a ∉ B := by
        by_contra h
        push_neg at h
        have hsub : Z ⊆ A ∩ B := fun x hx => mem_inter.2 ⟨hZA hx, h x hx⟩
        have := card_le_card hsub
        omega
      have hS : (((A ∩ B : Finset V)) : Set V).ncard < 2 * k := by
        rw [Set.ncard_coe_finset]
        omega
      have hconn := hc.2 _ hS
      have haS : a ∈ (((A ∩ B : Finset V)) : Set V)ᶜ := by simp [haB]
      have hbS : b ∈ (((A ∩ B : Finset V)) : Set V)ᶜ := by simp [(mem_sdiff.1 hb).2]
      obtain ⟨p⟩ := hconn.preconnected ⟨a, haS⟩ ⟨b, hbS⟩
      have key : ∀ (x y : ↥(((A ∩ B : Finset V)) : Set V)ᶜ)
          (q : (G.induce (((A ∩ B : Finset V)) : Set V)ᶜ).Walk x y),
          x.1 ∈ A → x.1 ∉ B → y.1 ∈ A ∧ y.1 ∉ B := by
        intro x y q
        induction q with
        | nil => exact fun h1 h2 => ⟨h1, h2⟩
        | @cons u v w h q ih =>
          intro h1 h2
          have hadj : G.Adj u.1 v.1 := h
          have hv := v.2
          simp only [Set.mem_compl_iff, coe_inter, Set.mem_inter_iff, mem_coe] at hv
          rcases hsep u.1 v.1 hadj with h' | h'
          · exact ih h'.2 (fun hvB => hv ⟨h'.2, hvB⟩)
          · exact absurd h'.1 h2
      exact (mem_sdiff.1 hb).2 (key _ _ p (hZA haZ) haB).1
    rw [hBA, rho_empty]
    exact Nat.zero_le _

/-- In a `2k`-connected graph with at least `8k|V|` edges, `(G, Z)` is linked for every `Z` with
`|Z| ≤ 2k`. -/
theorem isLinkedSet_of_connected (k : ℕ) (G : SimpleGraph V)
    (hc : Hamiltonicity.IsKConnected G (2 * k)) (he : 8 * k * Fintype.card V ≤ G.edgeSet.ncard)
    (Z : Finset V) (hZ : Z.card ≤ 2 * k) : IsLinkedSet G Z := by
  by_cases hZ1 : Z.card ≤ 1
  · exact isLinkedSet_of_linkedL (linkedL_of_card_le_one G hZ1)
  · exact isLinkedSet_of_isMassed k G Z hZ (isMassed_of_connected hc he hZ (by omega))

theorem isKLinked_of_forall_isLinkedSet {G : SimpleGraph V} {k : ℕ}
    (hV : 2 * k ≤ Fintype.card V) (h : ∀ Z : Finset V, Z.card ≤ 2 * k → IsLinkedSet G Z) :
    IsKLinked G k := by
  refine ⟨hV, fun s t hs ht hst => ?_⟩
  have hZ : (univ.image s ∪ univ.image t).card ≤ 2 * k := by
    calc _ ≤ (univ.image s).card + (univ.image t).card := card_union_le _ _
      _ ≤ k + k := Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
      _ = 2 * k := by ring
  obtain ⟨p, hp, hd, -⟩ := h _ hZ k s t (fun i => by simp) (fun i => by simp) hs ht hst
  exact ⟨p, hp, hd⟩

/-- **Corollary 1.2** (with `5k` replaced by `8k`): a `2k`-connected graph with at least `8k|V|`
edges is `k`-linked. -/
theorem isKLinked_of_connected_of_edges (k : ℕ) (G : SimpleGraph V)
    (hc : Hamiltonicity.IsKConnected G (2 * k)) (he : 8 * k * Fintype.card V ≤ G.edgeSet.ncard) :
    IsKLinked G k :=
  isKLinked_of_forall_isLinkedSet (by have := hc.1; omega) (isLinkedSet_of_connected k G hc he)

/-- A `m`-connected graph has minimum degree at least `m`. -/
theorem le_card_nb_of_connected {G : SimpleGraph V} {m : ℕ}
    (hc : Hamiltonicity.IsKConnected G m) (v : V) : m ≤ (nb G v).card := by
  by_contra hlt
  push_neg at hlt
  have hS : ((nb G v : Finset V) : Set V).ncard < m := by
    rw [Set.ncard_coe_finset]
    exact hlt
  have hconn := hc.2 _ hS
  obtain ⟨w, hw⟩ : ∃ w, w ∉ insert v (nb G v) := by
    by_contra h
    push_neg at h
    have : insert v (nb G v) = univ := eq_univ_of_forall h
    have h1 := card_insert_le v (nb G v)
    rw [this, card_univ] at h1
    have := hc.1
    omega
  rw [mem_insert, not_or] at hw
  have hvS : v ∈ ((nb G v : Finset V) : Set V)ᶜ := by simp
  have hwS : w ∈ ((nb G v : Finset V) : Set V)ᶜ := by simp [hw.2]
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hvS⟩ ⟨w, hwS⟩
  have hne : (⟨v, hvS⟩ : ↥((nb G v : Finset V) : Set V)ᶜ) ≠ ⟨w, hwS⟩ := by
    intro h
    exact hw.1 (congrArg Subtype.val h).symm
  obtain ⟨u, hu, -, -⟩ := Walk.exists_eq_cons_of_ne hne p
  have hadj : G.Adj v u.1 := hu
  exact u.2 (Finset.mem_coe.2 (mem_nb.2 hadj))

open Classical in
theorem mul_card_le_two_ncard {G : SimpleGraph V} {d : ℕ} (h : ∀ v, d ≤ (nb G v).card) :
    d * Fintype.card V ≤ 2 * G.edgeSet.ncard := by
  rw [ncard_edgeSet_eq, ← G.sum_degrees_eq_twice_card_edges]
  calc d * Fintype.card V = ∑ _v : V, d := by simp [mul_comm]
    _ ≤ ∑ v, G.degree v := sum_le_sum fun v _ => by rw [← card_nb_eq_degree]; exact h v

/-- **Corollary 1.3** (with `10k` replaced by `16k`): every `16k`-connected graph is
`k`-linked. -/
theorem isKLinked_of_connected (k : ℕ) (G : SimpleGraph V)
    (hc : Hamiltonicity.IsKConnected G (16 * k)) : IsKLinked G k := by
  have hc2 : Hamiltonicity.IsKConnected G (2 * k) :=
    ⟨by have := hc.1; omega, fun S hS => hc.2 S (by omega)⟩
  have he := mul_card_le_two_ncard (le_card_nb_of_connected hc)
  refine isKLinked_of_connected_of_edges k G hc2 ?_
  have e : 16 * k * Fintype.card V = 2 * (8 * k * Fintype.card V) := by ring
  rw [e] at he
  omega

theorem isLinkedPairs_of_forall_isLinkedSet {G : SimpleGraph V} {ℓ : ℕ}
    (h : ∀ Z : Finset V, Z.card ≤ 2 * ℓ → IsLinkedSet G Z) : IsLinkedPairs G ℓ := by
  classical
  intro s t hs ht hst
  set Z := univ.image s ∪ univ.image t with hZdef
  have hZ : Z.card ≤ 2 * ℓ := by
    calc _ ≤ (univ.image s).card + (univ.image t).card := card_union_le _ _
      _ ≤ ℓ + ℓ := Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
      _ = 2 * ℓ := by ring
  have hL := linkedL_of_isLinkedSet (h Z hZ)
  set I := univ.filter (fun i => s i ≠ t i) with hI
  have hsZ : ∀ i, s i ∈ Z := fun i => by simp [hZdef]
  have htZ : ∀ i, t i ∈ Z := fun i => by simp [hZdef]
  obtain ⟨P, hP⟩ := hL ℓ I s t (fun i _ => ⟨hsZ i, htZ i⟩) (by
    intro i hi j hj
    refine ⟨fun e => ?_, fun hij => ⟨fun e => hij (hs e), fun e => hij (ht e)⟩⟩
    have := hst i j e
    subst this
    exact (mem_filter.1 hi).2 e)
  let P' : Fin ℓ → List V := fun i => if s i = t i then [s i] else P i
  have hpath : ∀ i, IsPathL G (s i) (t i) (P' i) := by
    intro i
    by_cases h' : s i = t i
    · simp only [P', h', if_true]
      exact IsPathL.single _
    · simp only [P', h', if_false]
      exact hP.path i (mem_filter.2 ⟨mem_univ _, h'⟩)
  have hw : ∀ i, ∃ p : G.Walk (s i) (t i), p.IsPath ∧ p.support = P' i :=
    fun i => (hpath i).toWalk
  choose p hp hsupp using hw
  refine ⟨p, hp, fun i j hij x hx hx' => ?_⟩
  rw [hsupp] at hx hx'
  have hmix : ∀ a b, a ≠ b → s a ≠ t a → s b = t b → x ∈ P a → x = s b → False := by
    intro a b hab ha hb hxa hxb
    rcases hP.avoid a (mem_filter.2 ⟨mem_univ _, ha⟩) x hxa (hxb ▸ hsZ b) with h1 | h1
    · exact hab (hs (h1.symm.trans hxb))
    · exact hab (hst b a (hxb.symm.trans h1)).symm
  by_cases hi : s i = t i <;> by_cases hj : s j = t j
  · simp only [P', if_pos hi, if_pos hj, List.mem_singleton] at hx hx'
    exact hij (hs (hx.symm.trans hx'))
  · simp only [P', if_pos hi, if_neg hj, List.mem_singleton] at hx hx'
    exact hmix j i (Ne.symm hij) hj hi hx' hx
  · simp only [P', if_neg hi, if_pos hj, List.mem_singleton] at hx hx'
    exact hmix i j hij hi hj hx hx'
  · simp only [P', if_neg hi, if_neg hj] at hx hx'
    exact hP.disj i (mem_filter.2 ⟨mem_univ _, hi⟩) j (mem_filter.2 ⟨mem_univ _, hj⟩) hij x hx hx'

/-- Every `16k`-connected graph is `k`-linked in the sense of Delcourt–Postle. -/
theorem isLinkedPairs_of_connected (k : ℕ) (G : SimpleGraph V)
    (hc : Hamiltonicity.IsKConnected G (16 * k)) : IsLinkedPairs G k := by
  have hc2 : Hamiltonicity.IsKConnected G (2 * k) :=
    ⟨by have := hc.1; omega, fun S hS => hc.2 S (by omega)⟩
  have he := mul_card_le_two_ncard (le_card_nb_of_connected hc)
  have e : 16 * k * Fintype.card V = 2 * (8 * k * Fintype.card V) := by ring
  rw [e] at he
  exact isLinkedPairs_of_forall_isLinkedSet (isLinkedSet_of_connected k G hc2 (by omega))

/-- **Lemma 3.1.** A graph `J` with `2δ(J) ≥ |J| + 3k − 4` (written `|J| + 3k ≤ 2 deg v + 4` for
every vertex `v`) and at least `2k` vertices is `k`-linked. -/
theorem isKLinked_of_minDegree (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hV : 2 * k ≤ Fintype.card V) (h : ∀ v, Fintype.card V + 3 * k ≤ 2 * H.degree v + 4) :
    IsKLinked H k := by
  refine isKLinked_of_forall_isLinkedSet hV fun Z hZ => ?_
  have hl := linkedL_of_minDeg (H := H) (U := univ) (k := k) (fun u _ => by
    rw [inter_univ, card_univ, card_nb_eq_degree]
    exact h u) Z (subset_univ _) hZ
  exact isLinkedSet_of_linkedL (hl.mono (rs_le H univ))

/-- A walk of `G[U]` from a chain of `G` inside `U`. -/
theorem exists_induce_walk {H : SimpleGraph V} {U : Finset V} :
    ∀ (l : List V) (a b : ↥(U : Set V)), l.IsChain (rs H U).Adj → l.head? = some a.1 →
      l.getLast? = some b.1 →
      ∃ p : (H.induce (U : Set V)).Walk a b, p.support.map Subtype.val = l
  | [], a, b, _, ha, _ => by simp at ha
  | [x], a, b, _, ha, hb => by
    simp at ha hb
    have : a = b := Subtype.ext (ha.symm.trans hb)
    subst this
    exact ⟨Walk.nil, by simp [ha]⟩
  | x :: y :: r, a, b, hc, ha, hb => by
    simp at ha
    rw [List.isChain_cons_cons] at hc
    let c : ↥(U : Set V) := ⟨y, hc.1.2.2⟩
    obtain ⟨p, hp⟩ := exists_induce_walk (y :: r) c b hc.2 rfl (by simpa using hb)
    have hadj : (H.induce (U : Set V)).Adj a c := by
      show H.Adj a.1 y
      rw [← ha]
      exact hc.1.1
    exact ⟨Walk.cons hadj p, by simp [hp, ha]⟩

theorem isKLinked_induce {H : SimpleGraph V} {U : Finset V} {k : ℕ} (hU : 2 * k ≤ U.card)
    (h : ∀ Z ⊆ U, Z.card ≤ 2 * k → LinkedL (rs H U) Z) :
    IsKLinked (H.induce (U : Set V)) k := by
  classical
  refine ⟨by rw [← Set.toFinset_card]; simpa using hU, ?_⟩
  intro s t hs ht hst
  set Z := univ.image (fun i => (s i).1) ∪ univ.image (fun i => (t i).1) with hZdef
  have hZU : Z ⊆ U := by
    intro x hx
    simp only [hZdef, mem_union, mem_image, mem_univ, true_and] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (s i).2
    · exact (t i).2
  have hZ : Z.card ≤ 2 * k := by
    calc _ ≤ (univ.image (fun i => (s i).1)).card + (univ.image (fun i => (t i).1)).card :=
          card_union_le _ _
      _ ≤ k + k := Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
      _ = 2 * k := by ring
  obtain ⟨P, hP⟩ := h Z hZU hZ k univ (fun i => (s i).1) (fun i => (t i).1)
    (fun i _ => ⟨by simp [hZdef], by simp [hZdef]⟩)
    (fun i _ j _ => ⟨fun e => hst i j (Subtype.ext e),
      fun hij => ⟨fun e => hij (hs (Subtype.ext e)), fun e => hij (ht (Subtype.ext e))⟩⟩)
  have hw : ∀ i, ∃ p : (H.induce (U : Set V)).Walk (s i) (t i),
      p.support.map Subtype.val = P i :=
    fun i => exists_induce_walk (P i) (s i) (t i) (hP.path i (mem_univ i)).chain
      (hP.path i (mem_univ i)).head (hP.path i (mem_univ i)).last
  choose p hp using hw
  refine ⟨p, fun i => ?_, fun i j hij x hx hx' => ?_⟩
  · rw [Walk.isPath_def]
    have := (hP.path i (mem_univ i)).nodup
    rw [← hp i] at this
    exact this.of_map _
  · have h1 : x.1 ∈ P i := by rw [← hp i]; exact List.mem_map_of_mem hx
    have h2 : x.1 ∈ P j := by rw [← hp j]; exact List.mem_map_of_mem hx'
    exact hP.disj i (mem_univ i) j (mem_univ j) hij x.1 h1 h2

/-- **Theorem 1.5.** A nonempty graph with minimum degree at least `8k` on at most `16k` vertices
has a `k`-linked (induced) subgraph. -/
theorem exists_isKLinked_induce (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty V]
    (hdeg : ∀ v, 8 * k ≤ H.degree v) (hV : Fintype.card V ≤ 16 * k) :
    ∃ U : Finset V, IsKLinked (H.induce (U : Set V)) k := by
  obtain ⟨U', -, hcard, hlink⟩ := dense8 k H univ univ_nonempty
    (fun u _ => by rw [inter_univ, card_nb_eq_degree]; exact hdeg u)
    (by rw [card_univ]; omega)
  exact ⟨U', isKLinked_induce hcard hlink⟩

/-- Sanity check: a complete graph on at least `2k` vertices is `k`-linked. -/
theorem isKLinked_top (k : ℕ) (hV : 2 * k ≤ Fintype.card V) : IsKLinked (⊤ : SimpleGraph V) k := by
  refine ⟨hV, fun s t hs ht hst => ⟨fun i => Walk.cons (by simpa using hst i i) Walk.nil,
    fun i => ?_, fun i j hij x hx hx' => ?_⟩⟩
  · rw [Walk.isPath_def]
    simp [hst i i]
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact hij (hs h)
    · exact hst i j h
    · exact hst j i h.symm
    · exact hij (ht h)

end ThomasWollan
