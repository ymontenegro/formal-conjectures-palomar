/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import ThomasWollan.Spec
public import ThomasWollan.PathList

/-!
# Linkages as families of vertex lists

* `rs G B`: the graph `G[B]` on the same vertex type (edges of `G` with both ends in `B`).
* `IsLinkage G X I s t P`: the lists `P i`, `i ∈ I`, are pairwise disjoint paths from `s i` to
  `t i` whose only vertices in `X` are their ends.
* `LinkedL G X`: every family of pairs of distinct vertices of `X`, indexed by a subset `I` of some
  `Fin n`, has a linkage; `linkedL_iff` shows it is the paper's notion `IsLinkedSet G X`.
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*}

/-- The subgraph of `G` induced on `B`, as a graph on the whole vertex type. -/
abbrev rs (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ B ∧ v ∈ B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

@[simp] theorem rs_adj {G : SimpleGraph V} {B : Finset V} {u v : V} :
    (rs G B).Adj u v ↔ G.Adj u v ∧ u ∈ B ∧ v ∈ B := Iff.rfl

theorem rs_le (G : SimpleGraph V) (B : Finset V) : rs G B ≤ G := fun _ _ h => h.1

theorem rs_mono (G : SimpleGraph V) {B C : Finset V} (h : B ⊆ C) : rs G B ≤ rs G C :=
  fun _ _ hh => ⟨hh.1, h hh.2.1, h hh.2.2⟩

/-- A path of `rs G B` starting in `B` lies in `B`. -/
theorem IsPathL.mem_of_rs {G : SimpleGraph V} {B : Finset V} {a b : V} {l : List V}
    (h : IsPathL (rs G B) a b l) (ha : a ∈ B) : ∀ x ∈ l, x ∈ B :=
  chain_mem_of_closed (B := (B : Set V)) (fun _ _ _ hxy => hxy.2.2) l a h.chain h.head ha

/-- Pairwise distinctness of the terminals `s i`, `t i`, `i ∈ I`. -/
def Dist {n : ℕ} (I : Finset (Fin n)) (s t : Fin n → V) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, s i ≠ t j ∧ (i ≠ j → s i ≠ s j ∧ t i ≠ t j)

/-- `P` is a linkage of the pairs `(s i, t i)`, `i ∈ I`, in `G`, with no internal vertex in `X`. -/
structure IsLinkage (G : SimpleGraph V) (X : Finset V) {n : ℕ} (I : Finset (Fin n))
    (s t : Fin n → V) (P : Fin n → List V) : Prop where
  path : ∀ i ∈ I, IsPathL G (s i) (t i) (P i)
  avoid : ∀ i ∈ I, ∀ x ∈ P i, x ∈ X → x = s i ∨ x = t i
  disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ P i, x ∉ P j

/-- `(G, X)` is linked (list form, arbitrary index subsets). -/
def LinkedL (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n)) (s t : Fin n → V), (∀ i ∈ I, s i ∈ X ∧ t i ∈ X) →
    Dist I s t → ∃ P, IsLinkage G X I s t P

theorem IsLinkage.mono {G H : SimpleGraph V} {X : Finset V} {n : ℕ} {I : Finset (Fin n)}
    {s t : Fin n → V} {P : Fin n → List V} (h : IsLinkage G X I s t P) (hGH : G ≤ H) :
    IsLinkage H X I s t P :=
  ⟨fun i hi => (h.path i hi).mono hGH, h.avoid, h.disj⟩

theorem LinkedL.mono {G H : SimpleGraph V} {X : Finset V} (h : LinkedL G X) (hGH : G ≤ H) :
    LinkedL H X := fun n I s t hX hD => by
  obtain ⟨P, hP⟩ := h n I s t hX hD
  exact ⟨P, hP.mono hGH⟩

theorem LinkedL.anti {G : SimpleGraph V} {X Z : Finset V} (h : LinkedL G X) (hZ : Z ⊆ X) :
    LinkedL G Z := fun n I s t hX hD => by
  obtain ⟨P, hP⟩ := h n I s t (fun i hi => ⟨hZ (hX i hi).1, hZ (hX i hi).2⟩) hD
  exact ⟨P, hP.path, fun i hi x hx hxZ => hP.avoid i hi x hx (hZ hxZ), hP.disj⟩

theorem IsLinkage.empty (G : SimpleGraph V) (X : Finset V) {n : ℕ} (s t : Fin n → V)
    (P : Fin n → List V) : IsLinkage G X ∅ s t P :=
  ⟨by simp, by simp, by simp⟩

/-- A set with at most one vertex is linked. -/
theorem linkedL_of_card_le_one (G : SimpleGraph V) {X : Finset V} (hX : X.card ≤ 1) :
    LinkedL G X := by
  intro n I s t hXI hD
  have hI : I = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact (hD i hi i hi).1 (Finset.card_le_one.1 hX _ (hXI i hi).1 _ (hXI i hi).2)
  subst hI
  exact ⟨fun _ => [], IsLinkage.empty G X s t _⟩

/-! ### Equivalence with the definition of the paper -/

theorem linkedL_of_isLinkedSet [DecidableEq V] {G : SimpleGraph V} {X : Finset V}
    (h : IsLinkedSet G X) : LinkedL G X := by
  intro n I s t hX hD
  let e : I ≃ Fin I.card := I.equivFin
  let s' : Fin I.card → V := fun j => s (e.symm j)
  let t' : Fin I.card → V := fun j => t (e.symm j)
  have hne : ∀ j j', j ≠ j' → (e.symm j : Fin n) ≠ e.symm j' := by
    intro j j' hjj' h'
    exact hjj' (e.symm.injective (Subtype.ext h'))
  obtain ⟨p, hp, hdisj, havoid⟩ := h I.card s' t'
    (fun j => (hX _ (e.symm j).2).1) (fun j => (hX _ (e.symm j).2).2)
    (fun j j' hjj' => by
      by_contra hne'
      exact (hD _ (e.symm j).2 _ (e.symm j').2).2 (hne j j' hne') |>.1 hjj')
    (fun j j' hjj' => by
      by_contra hne'
      exact (hD _ (e.symm j).2 _ (e.symm j').2).2 (hne j j' hne') |>.2 hjj')
    (fun j j' => (hD _ (e.symm j).2 _ (e.symm j').2).1)
  classical
  refine ⟨fun i => if hi : i ∈ I then (p (e ⟨i, hi⟩)).support else [], ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true]
    have := IsPathL.ofWalk _ (hp (e ⟨i, hi⟩))
    simpa [s', t'] using this
  · intro i hi x hx hxX
    simp only [hi, dite_true] at hx
    simpa [s', t'] using havoid _ x hx hxX
  · intro i hi j hj hij x hx hx'
    simp only [hi, hj, dite_true] at hx hx'
    refine hdisj _ _ ?_ x hx hx'
    intro h'
    exact hij (by simpa using congrArg Subtype.val (e.injective h'))

theorem isLinkedSet_of_linkedL {G : SimpleGraph V} {X : Finset V} (h : LinkedL G X) :
    IsLinkedSet G X := by
  intro l s t hs ht hsi hti hst
  obtain ⟨P, hP⟩ := h l univ s t (fun i _ => ⟨hs i, ht i⟩)
    (fun i _ j _ => ⟨hst i j, fun hij => ⟨fun e => hij (hsi e), fun e => hij (hti e)⟩⟩)
  have hw : ∀ i, ∃ p : G.Walk (s i) (t i), p.IsPath ∧ p.support = P i :=
    fun i => (hP.path i (mem_univ i)).toWalk
  choose p hp hsupp using hw
  refine ⟨p, hp, ?_, ?_⟩
  · intro i j hij x hx hx'
    rw [hsupp] at hx hx'
    exact hP.disj i (mem_univ i) j (mem_univ j) hij x hx hx'
  · intro i x hx hxX
    rw [hsupp] at hx
    exact hP.avoid i (mem_univ i) x hx hxX

theorem linkedL_iff [DecidableEq V] {G : SimpleGraph V} {X : Finset V} :
    LinkedL G X ↔ IsLinkedSet G X :=
  ⟨isLinkedSet_of_linkedL, linkedL_of_isLinkedSet⟩

/-! ### Adding an edge inside `X` -/

/-- A linkage in `G + xy` (with `x, y ∈ X`) of pairs none of which is `{x, y}` is a linkage
in `G`. -/
theorem IsLinkage.of_sup_edge {G : SimpleGraph V} {X : Finset V} {x y : V} (hx : x ∈ X)
    (hy : y ∈ X) {n : ℕ} {I : Finset (Fin n)} {s t : Fin n → V} {P : Fin n → List V}
    (h : IsLinkage (G ⊔ SimpleGraph.edge x y) X I s t P)
    (hpair : ∀ i ∈ I, ¬ ((s i = x ∧ t i = y) ∨ (s i = y ∧ t i = x))) :
    IsLinkage G X I s t P := by
  refine ⟨fun i hi => (h.path i hi).imp_on ?_, h.avoid, h.disj⟩
  intro u hu v hv huv
  rcases huv with huv | huv
  · exact huv
  · exfalso
    rw [SimpleGraph.edge_adj] at huv
    obtain ⟨hxy, hne⟩ := huv
    have hu' : u ∈ X := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hv' : v ∈ X := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have h1 := h.avoid i hi u hu hu'
    have h2 := h.avoid i hi v hv hv'
    apply hpair i hi
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      first
      | exact absurd (h1.trans h2.symm) hne
      | (subst h1; subst h2; simp)

end ThomasWollan
