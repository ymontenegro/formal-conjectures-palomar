/-
Copyright 2026 Yerko Montenegro. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import LovaszPathRemoval.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

/-!
# Reachability and induced paths

Adapted from the proof of the case k = 1 at
[revision 35f2531](https://github.com/ymontenegro/formal-conjectures-palomar/blob/35f2531c13eaa472944b680b6bd92dc880b84eb8/lovasz-path-removal/LovaszPathRemoval/One.lean).
-/

@[expose] public section

namespace LovaszPathRemoval

open SimpleGraph Relation

variable {V : Type*} {G : SimpleGraph V}

/-- `RIn G A u v`: `v` is reached from `u` by steps along edges of `G` between vertices of `A`. -/
def RIn (G : SimpleGraph V) (A : Set V) : V → V → Prop :=
  ReflTransGen fun a b => a ∈ A ∧ b ∈ A ∧ G.Adj a b

namespace RIn

variable {A B : Set V} {u v w : V}

theorem rfl' : RIn G A u u := ReflTransGen.refl

theorem single (ha : u ∈ A) (hb : v ∈ A) (h : G.Adj u v) : RIn G A u v :=
  ReflTransGen.single ⟨ha, hb, h⟩

theorem trans (h₁ : RIn G A u v) (h₂ : RIn G A v w) : RIn G A u w :=
  ReflTransGen.trans h₁ h₂

theorem symm (h : RIn G A u v) : RIn G A v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

theorem tail (h : RIn G A u v) (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w) : RIn G A u w :=
  ReflTransGen.tail h ⟨hv, hw, hvw⟩

theorem eq_or_mem (h : RIn G A u v) : v = u ∨ v ∈ A := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc _ => exact Or.inr hbc.2.1

theorem mem_of_mem (h : RIn G A u v) (hu : u ∈ A) : v ∈ A :=
  (h.eq_or_mem).elim (fun e => e ▸ hu) id

/-- A set that is closed under steps inside `A` contains everything reached from its members. -/
theorem closed (W : Set V) (hW : ∀ a ∈ W, ∀ b, a ∈ A → b ∈ A → G.Adj a b → b ∈ W)
    (hu : u ∈ W) (h : RIn G A u v) : v ∈ W := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hW _ ih _ hbc.1 hbc.2.1 hbc.2.2

theorem mono_of (h : RIn G A u v) (hB : ∀ w, RIn G A u w → w ∈ B) : RIn G B u v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c hab hbc ih =>
    exact ReflTransGen.tail ih ⟨hB b hab, hB c (ReflTransGen.tail hab hbc), hbc.2.2⟩

end RIn

/-! ### Reachability and connectivity -/

theorem rIn_of_connected {A : Set V} (h : (G.induce A).Connected) {u v : V} (hu : u ∈ A)
    (hv : v ∈ A) : RIn G A u v := by
  obtain ⟨p⟩ := h.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  suffices ∀ (a b : A) (_ : (G.induce A).Walk a b), RIn G A a b from this _ _ p
  intro a b p
  induction p with
  | nil => exact RIn.rfl'
  | cons h _ ih => exact ReflTransGen.head ⟨Subtype.prop _, Subtype.prop _, h⟩ ih

theorem connected_of_rIn {A : Set V} (hne : A.Nonempty)
    (h : ∀ u ∈ A, ∀ v ∈ A, RIn G A u v) : (G.induce A).Connected := by
  have key : ∀ u v, RIn G A u v → ∀ (hu : u ∈ A) (hv : v ∈ A),
      (G.induce A).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | refl => intro _ _; exact Reachable.refl _
    | @tail b c _ hbc ih =>
      intro hu hc
      have hadj : (G.induce A).Adj ⟨b, hbc.1⟩ ⟨c, hc⟩ := hbc.2.2
      exact (ih hu hbc.1).trans hadj.reachable
  obtain ⟨a, ha⟩ := hne
  have : Nonempty A := ⟨⟨a, ha⟩⟩
  exact ⟨fun u v => key _ _ (h _ u.2 _ v.2) u.2 v.2⟩

section Fintype

variable [Fintype V]

theorem isKConnected_rIn {k : ℕ} (hG : G.IsKConnected k) {T : Finset V} (hT : T.card < k)
    {u v : V} (hu : u ∉ T) (hv : v ∉ T) : RIn G (↑T : Set V)ᶜ u v :=
  rIn_of_connected (hG.2 T hT) (by simpa using hu) (by simpa using hv)

/-- In a `k`-connected graph, a vertex has at least `k` neighbours. -/
theorem le_card_of_nbrs {k : ℕ} (hG : G.IsKConnected k) {v : V} {T : Finset V} (hv : v ∉ T)
    (hN : ∀ w, G.Adj v w → w ∈ T) : k ≤ T.card := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hcard : (insert v T).card < Fintype.card V := by
    have := Finset.card_insert_le v T
    have := hG.1
    omega
  obtain ⟨z, hz⟩ : ∃ z, z ∉ insert v T := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  rw [Finset.mem_insert, not_or] at hz
  have hr := isKConnected_rIn hG hlt hv hz.2
  have : z ∈ ({v} : Set V) := by
    refine RIn.closed {v} (fun a ha b _ hb hab => ?_) rfl hr
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact absurd (hN b hab) (by simpa using hb)
  exact hz.1 this

end Fintype

/-! ### Paths -/

section Paths

variable {x y : V}

theorem getVert_inj {P : G.Walk x y} (hP : P.IsPath) {i j : ℕ} (hi : i ≤ P.length)
    (hj : j ≤ P.length) (h : P.getVert i = P.getVert j) : i = j :=
  hP.getVert_injOn (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr hj) h

/-- On an induced path, two vertices are adjacent only if they are consecutive. -/
theorem adj_getVert_index {P : G.Walk x y} (hP : P.IsPath) (hI : P.toSubgraph.IsInduced)
    {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length) (h : G.Adj (P.getVert i) (P.getVert j)) :
    i + 1 = j ∨ j + 1 = i := by
  have h' := hI (P.mem_verts_toSubgraph.mpr (P.getVert_mem_support i))
    (P.mem_verts_toSubgraph.mpr (P.getVert_mem_support j)) h
  obtain ⟨k, hk, hkl⟩ := (Walk.toSubgraph_adj_iff P).mp h'
  rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := getVert_inj hP (by omega) hi h1
    have e2 := getVert_inj hP (by omega) hj h2
    left; omega
  · have e1 := getVert_inj hP (by omega) hj h1
    have e2 := getVert_inj hP (by omega) hi h2
    right; omega

theorem exists_walk_of_rIn {A : Set V} (hx : x ∈ A) (h : RIn G A x y) :
    ∃ W : G.Walk x y, ∀ v ∈ W.support, v ∈ A := by
  induction h with
  | refl => exact ⟨Walk.nil, by simp [hx]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨W.concat hbc.2.2, fun v hv => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hW v hv
    · exact hbc.2.1

/-- A shortest `x`–`y` walk inside `A` is an induced path. -/
theorem exists_induced_path {A : Set V} (hx : x ∈ A) (h : RIn G A x y) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧ ∀ v ∈ P.support, v ∈ A := by
  classical
  have hex : ∃ n, ∃ W : G.Walk x y, (∀ v ∈ W.support, v ∈ A) ∧ W.length = n := by
    obtain ⟨W, hW⟩ := exists_walk_of_rIn hx h
    exact ⟨_, W, hW, rfl⟩
  obtain ⟨W, hWA, hWl⟩ := Nat.find_spec hex
  have hmin : ∀ W' : G.Walk x y, (∀ v ∈ W'.support, v ∈ A) → Nat.find hex ≤ W'.length :=
    fun W' hW' => Nat.find_min' hex ⟨W', hW', rfl⟩
  have hPA : ∀ v ∈ W.bypass.support, v ∈ A :=
    fun v hv => hWA v (W.support_bypass_subset_support hv)
  have hPl : W.bypass.length = Nat.find hex :=
    le_antisymm (hWl ▸ W.length_bypass_le_length) (hmin _ hPA)
  refine ⟨W.bypass, W.bypass_isPath, ?_, hPA⟩
  set P := W.bypass
  have key : ∀ i j, i ≤ P.length → j ≤ P.length → i < j →
      G.Adj (P.getVert i) (P.getVert j) → j = i + 1 := by
    intro i j hi hj hij hadj
    by_contra hne
    let W' : G.Walk x y := (P.take i).append (Walk.cons hadj (P.drop j))
    have hW'A : ∀ v ∈ W'.support, v ∈ A := by
      intro v hv
      rw [Walk.mem_support_append_iff] at hv
      rcases hv with hv | hv
      · rw [Walk.support_take] at hv
        exact hPA v (List.mem_of_mem_take hv)
      · rw [Walk.support_cons] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hPA _ (P.getVert_mem_support i)
        · rw [Walk.drop_support_eq_support_drop_min] at hv
          exact hPA v (List.mem_of_mem_drop hv)
    have hlen : W'.length = i + 1 + (P.length - j) := by
      simp only [W', Walk.length_append, Walk.take_length, Walk.length_cons, Walk.drop_length]
      omega
    have := hmin W' hW'A
    omega
  intro u hu v hv huv
  rw [Walk.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hu hv
  obtain ⟨i, rfl, hi⟩ := hu
  obtain ⟨j, rfl, hj⟩ := hv
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain rfl := key i j hi hj hij huv
    exact P.toSubgraph_adj_getVert (by omega)
  · exact (huv.ne rfl).elim
  · obtain rfl := key j i hj hi hij huv.symm
    exact (P.toSubgraph_adj_getVert (by omega)).symm

end Paths

end LovaszPathRemoval
