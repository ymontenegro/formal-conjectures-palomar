/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Degree

/-! # Cuts, short paths and the zero case -/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} {G H : SimpleGraph V} {x y : V} {k m : ℕ}

theorem transfer {A B : Set V} (h : A ⊆ B)
    (hadj : ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → H.Adj a b) (hr : RIn G A x y) :
    RIn H B x y := by
  induction hr with
  | refl => exact RIn.rfl'
  | tail _ he ih =>
    exact ih.tail (h he.1) (h he.2.1) (hadj _ he.1 _ he.2.1 he.2.2)

variable [Fintype V]

theorem nonempty_compl {T : Finset V} (h : T.card < Fintype.card V) :
    ((T : Set V)ᶜ).Nonempty := by
  by_contra hn
  have he : T = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v =>
    Classical.byContradiction fun hv => hn ⟨v, hv⟩
  rw [he, Finset.card_univ] at h
  exact h.false

theorem smaller (hg : G.IsKConnected m) (hk : k ≤ m) : G.IsKConnected k :=
  ⟨lt_of_le_of_lt hk hg.1, fun s hs => hg.2 s (lt_of_lt_of_le hs hk)⟩

/-- Both sides of a bad cut are nonempty. Its left side is closed off the cut. -/
theorem bad_cut (hc : k < Fintype.card V) (hf : ¬G.IsKConnected k) :
    ∃ (T : Finset V) (D : Set V), T.card < k ∧ D.Nonempty ∧
      D ⊆ (T : Set V)ᶜ ∧ (∃ z, z ∉ T ∧ z ∉ D) ∧
      ∀ v ∈ D, ∀ w, G.Adj v w → w ∈ D ∨ w ∈ T := by
  have ht : ∃ T : Finset V, T.card < k ∧ ¬(G.induce (T : Set V)ᶜ).Connected := by
    by_contra! h
    exact hf ⟨hc, h⟩
  obtain ⟨T, hT, hn⟩ := ht
  have hu := nonempty_compl (hT.trans hc)
  have hp : ∃ x ∈ (T : Set V)ᶜ, ∃ y ∈ (T : Set V)ᶜ, ¬ RIn G (T : Set V)ᶜ x y := by
    by_contra! h
    exact hn (connected_of_rIn hu h)
  obtain ⟨x, hx, y, hy, hxy⟩ := hp
  let D := {v | RIn G (T : Set V)ᶜ x v}
  refine ⟨T, D, hT, ⟨x, RIn.rfl'⟩, fun _ hv => RIn.mem_of_mem hv hx,
    ⟨y, hy, hxy⟩, fun v hv w he => ?_⟩
  by_cases hw : w ∈ T
  · exact .inr hw
  · exact .inl (RIn.tail hv (RIn.mem_of_mem hv hx) hw he)

/-- If a deletion only changes edges at x, keeping one neighbor outside the cut suffices. -/
theorem delete_at_one (hg : G.IsKConnected m) (hk : k < m)
    (haway : ∀ a, a ≠ x → ∀ b, b ≠ x → G.Adj a b → H.Adj a b)
    (hnear : k ≤ (H.neighborSet x).ncard) : H.IsKConnected k := by
  refine ⟨hk.trans hg.1, fun T ht => ?_⟩
  let S := insert x T
  have hs : S.card < m :=
    lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega)
  have he : ∃ w, w ∉ T ∧ H.Adj x w := by
    by_contra! hn
    have h : H.neighborSet x ⊆ (T : Set V) := fun w hw =>
      Classical.byContradiction (fun hnw => hn w hnw hw)
    have hc := hnear.trans (Set.ncard_le_ncard h)
    rw [Set.ncard_coe_finset] at hc
    omega
  obtain ⟨w, hw, hxw⟩ := he
  have hws : w ∉ S := by simp [S, hw, hxw.ne.symm]
  have hr (a : V) (ha : a ∉ T) : RIn H (T : Set V)ᶜ a w := by
    by_cases heq : a = x
    · exact RIn.single ha hw (heq.symm ▸ hxw)
    have has : a ∉ S := by simp [S, ha, heq]
    apply transfer (G := G) (A := (S : Set V)ᶜ) _ _ (isKConnected_rIn hg hs has hws)
    · exact fun _ h h' => h (Finset.mem_insert_of_mem h')
    · exact fun a ha b hb => haway a (fun h => ha (Finset.mem_insert.mpr (.inl h)))
        b (fun h => hb (Finset.mem_insert.mpr (.inl h)))
  exact connected_of_rIn (nonempty_compl (ht.trans (hk.trans hg.1)))
    fun a ha b hb => (hr a ha).trans (hr b hb).symm

theorem short (hg : G.IsKConnected m) (hk : k < m) (h : x = y ∨ G.Adj x y) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.deleteEdges P.edgeSet) k := by
  let A : Set V := {x, y}
  have hx : x ∈ A := by simp [A]
  have hr : RIn G A x y := by
    rcases h with rfl | ha
    · exact RIn.rfl'
    · exact RIn.single hx (by simp [A]) ha
  obtain ⟨P, hp, hi, hs⟩ := exists_induced_path hx hr
  have he {a b : V} (hab : s(a, b) ∈ P.edgeSet) : a = x ∨ a = y := by
    simpa [A] using hs a (edge_ends hab).1
  refine ⟨P, hp, hi, delete_at_one (x := x) hg hk ?_ ?_⟩
  · intro a ha b hb hab
    refine deleteEdges_adj.mpr ⟨hab, fun hd => ?_⟩
    have he1 := (he hd).resolve_left ha
    rw [Sym2.eq_swap] at hd
    have he2 := (he hd).resolve_left hb
    exact hab.ne (he1.trans he2.symm)
  · have hsub : G.neighborSet x ⊆
        (G.deleteEdges P.edgeSet).neighborSet x ∪ {y} := by
      intro a ha
      by_cases hd : s(x, a) ∈ P.edgeSet
      · rw [Sym2.eq_swap] at hd
        exact .inr ((he hd).resolve_left (show G.Adj x a from ha).ne.symm)
      · exact .inl (deleteEdges_adj.mpr ⟨ha, hd⟩)
    have hc := (min_degree hg x).trans
      ((Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _))
    rw [Set.ncard_singleton] at hc
    omega

theorem any_path (hg : G.IsKConnected m) (hm : 0 < m) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced := by
  have hr := isKConnected_rIn hg (T := ∅) (by simpa using hm)
    (u := x) (v := y) (by simp) (by simp)
  obtain ⟨P, hp, hi, _⟩ := exists_induced_path (by simp) hr
  exact ⟨P, hp, hi⟩

theorem zero (hg : G.IsKConnected m) (hm : 0 < m) (x y : V) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (G.deleteEdges P.edgeSet) 0 := by
  obtain ⟨P, hp, hi⟩ := any_path hg hm x y
  exact ⟨P, hp, hi, hm.trans hg.1, fun T ht => (Nat.not_lt_zero _ ht).elim⟩

end LovaszPathRemoval.Edge
