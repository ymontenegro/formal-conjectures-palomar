/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import ThomasWollan.MinBasic

/-!
# The minimal counterexample (Thomas–Wollan, Theorem 1.4) and Theorem 1.1

`Ctx α k G W X` bundles the hypotheses of the inductive step: `(G[W], X)` is `αk`-massed,
`|X| ≤ 2k`, `(G, X)` is not linked, and every instance of smaller measure is linked.

* `Ctx.no_rigid_lt` (Claim 2.1), `Ctx.no_rigid_le` (Claims 2.1–2.2): no rigid separation of
  order at most `|X|`.
* `Ctx.exists_bad` (condition (7)): a failing family of pairs such that all non-adjacent pairs of
  `X` are among its pairs.
* `Ctx.common_nbrs` (Claim 2.3, repaired): adjacent `u, v`, `u ∉ X`, have at least `αk − 1`
  common neighbours.
* `Ctx.exists_small_deg` (Claim 2.4): some `v ∈ W − X` has degree `< 2αk`.
* `linkedL_main` (Theorem 1.4 ⇒ Theorem 1.1, for every `α ≥ 3`): given the "dense subgraph"
  property for `α`, every `αk`-massed `(G[W], X)` with `|X| ≤ 2k` is linked.
-/

@[expose] public section

open SimpleGraph Finset

namespace ThomasWollan

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical

/-- Hypotheses of the inductive step. -/
structure Ctx (α k : ℕ) (G : SimpleGraph V) (W X : Finset V) : Prop where
  supp : Supp G W
  sub : X ⊆ W
  card : X.card ≤ 2 * k
  massed : MassedW G W X (α * k)
  notLinked : ¬ LinkedL G X
  ih : IH α k G W X

variable {α k : ℕ} {G : SimpleGraph V} {W X : Finset V}

/-- Composing a separation `(A, B)` with a separation `(A'', B'')` of `G[B]`. -/
theorem sep_compose {H : SimpleGraph V} {W0 A B A'' B'' : Finset V} (hAB : A ∪ B = W0)
    (hsep : IsSep H A B) (hAB'' : A'' ∪ B'' = B) (hsep'' : IsSep (rs H B) A'' B'')
    (hsub : A ∩ B ⊆ A'') :
    (A ∪ A'') ∪ B'' = W0 ∧ IsSep H (A ∪ A'') B'' ∧
      ((A ∪ A'') ∩ B'').card ≤ (A'' ∩ B'').card ∧ B'' \ (A ∪ A'') = B'' \ A'' := by
  have hB''B : B'' ⊆ B := fun x hx => hAB'' ▸ mem_union_right _ hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hAB, ← hAB'', union_assoc]
    try (ext x; simp only [mem_union]; tauto)
  · intro x y hxy
    rcases hsep x y hxy with h' | h'
    · exact Or.inl ⟨mem_union_left _ h'.1, mem_union_left _ h'.2⟩
    · rcases hsep'' x y ⟨hxy, h'.1, h'.2⟩ with h'' | h''
      · exact Or.inl ⟨mem_union_right _ h''.1, mem_union_right _ h''.2⟩
      · exact Or.inr h''
  · apply card_le_card
    intro x hx
    rw [mem_inter, mem_union] at hx
    rcases hx.1 with h' | h'
    · exact mem_inter.2 ⟨hsub (mem_inter.2 ⟨h', hB''B hx.2⟩), hx.2⟩
    · exact mem_inter.2 ⟨h', hx.2⟩
  · ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      rcases h with h | h
      · exact h2 (hsub (mem_inter.2 ⟨h, hB''B h1⟩))
      · exact h2 h

theorem rho_rs_eq {H : SimpleGraph V} {A B : Finset V} (hsep : IsSep H A B) :
    rho (rs H B) (B \ A) = rho H (B \ A) := by
  apply rho_congr
  intro x y hx
  rw [mem_sdiff] at hx
  constructor
  · intro h'
    exact h'.1
  · intro h'
    rcases hsep x y h' with h'' | h''
    · exact absurd h''.1 hx.2
    · exact ⟨h', h''.1, h''.2⟩

theorem sdiff_inter_eq (A B : Finset V) : B \ (A ∩ B) = B \ A := by
  ext x; simp only [mem_sdiff, mem_inter]; tauto

/-- A separation of order at most `|X|` with a heavy side gives a massed piece. -/
theorem Ctx.massed_restrict (c : Ctx α k G W X) {A B : Finset V} (hAB : A ∪ B = W)
    (hsep : IsSep G A B) (hXA : X ⊆ A) (hord : (A ∩ B).card ≤ X.card)
    (hρ : α * k * (B \ A).card < rho G (B \ A)) : MassedW (rs G B) B (A ∩ B) (α * k) := by
  refine ⟨?_, ?_⟩
  · rw [sdiff_inter_eq, rho_rs_eq hsep]
    exact hρ
  · intro A'' B'' hAB'' hsep'' hX'' hord''
    obtain ⟨h1, h2, h3, h4⟩ := sep_compose hAB hsep hAB'' hsep'' hX''
    have := c.massed.2 (A ∪ A'') B'' h1 h2 (hXA.trans subset_union_left) (by omega)
    rw [h4] at this
    exact (rho_mono (rs_le G B) le_rfl).trans this

/-! ### Claim 2.1 -/

theorem Ctx.no_rigid_lt_aux (c : Ctx α k G W X) {A B : Finset V} (hr : IsRigid G W X A B)
    (hord : (A ∩ B).card < X.card)
    (hmin : ∀ A' B', IsRigid G W X A' B' → (A' ∩ B').card < X.card → A.card ≤ A'.card) :
    False := by
  obtain ⟨hAB, hsep, hXA, hBA, hlink⟩ := hr
  set G' : SimpleGraph V := rs G A ⊔ cliq (A ∩ B) with hG'
  have hG'adj : ∀ x y, G'.Adj x y ↔
      (G.Adj x y ∧ x ∈ A ∧ y ∈ A) ∨ (x ≠ y ∧ x ∈ A ∩ B ∧ y ∈ A ∩ B) := by
    intro x y
    simp only [hG', SimpleGraph.sup_adj, rs_adj, cliq_adj]
  have hAW : A ⊆ W := hAB ▸ subset_union_left
  have hAlt : A.card < W.card := by
    apply card_lt_card
    refine ssubset_of_subset_of_ne hAW ?_
    intro hAeq
    obtain ⟨b, hb⟩ := hBA
    rw [mem_sdiff] at hb
    exact hb.2 (hAeq ▸ hAB ▸ mem_union_right _ hb.1)
  have hsuppG' : Supp G' A := by
    intro x y hxy
    rcases (hG'adj x y).1 hxy with h | h
    · exact h.2.1
    · exact (mem_inter.1 h.2.1).1
  have hmemAB : ∀ x, x ∈ W → x ∉ B \ A → x ∈ A := by
    intro x hx hxBA
    rw [← hAB, mem_union] at hx
    rw [mem_sdiff] at hxBA
    tauto
  have hρ1 : rho G (W \ X) ≤ rho G (B \ A) + rho G' (A \ X) := by
    rw [rho_eq, rho_eq, rho_eq]
    calc (Ed G (W \ X)).card ≤ (Ed G (B \ A) ∪ Ed G' (A \ X)).card := by
          apply card_le_card
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            rw [mk_mem_Ed] at he
            rw [mem_union, mk_mem_Ed, mk_mem_Ed]
            by_cases hx : x ∈ B \ A
            · exact Or.inl ⟨he.1, Or.inl hx⟩
            by_cases hy : y ∈ B \ A
            · exact Or.inl ⟨he.1, Or.inr hy⟩
            have hxA := hmemAB x (c.supp.left he.1) hx
            have hyA := hmemAB y (c.supp.right he.1) hy
            refine Or.inr ⟨(hG'adj x y).2 (Or.inl ⟨he.1, hxA, hyA⟩), ?_⟩
            rcases he.2 with h | h
            · exact Or.inl (mem_sdiff.2 ⟨hxA, (mem_sdiff.1 h).2⟩)
            · exact Or.inr (mem_sdiff.2 ⟨hyA, (mem_sdiff.1 h).2⟩)
      _ ≤ _ := card_union_le _ _
  have hcardWX : (W \ X).card = (A \ X).card + (B \ A).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxW, hxX⟩
        by_cases hxA : x ∈ A
        · exact Or.inl ⟨hxA, hxX⟩
        · rw [← hAB, mem_union] at hxW
          exact Or.inr ⟨hxW.resolve_left hxA, hxA⟩
      · rintro (⟨hxA, hxX⟩ | ⟨hxB, hxA⟩)
        · exact ⟨hAB ▸ mem_union_left _ hxA, hxX⟩
        · exact ⟨hAB ▸ mem_union_right _ hxB, fun h => hxA (hXA h)⟩
    · rw [Finset.disjoint_left]
      intro x h1 h2
      exact (mem_sdiff.1 h2).2 (mem_sdiff.1 h1).1
  have h2 := c.massed.2 A B hAB hsep hXA hord
  have h1 := c.massed.1
  have hG'1 : α * k * (A \ X).card < rho G' (A \ X) := by
    rw [hcardWX, mul_add] at h1
    omega
  have hnot : ¬ MassedW G' A X (α * k) := by
    intro hm
    have hl := c.ih G' A X (meas_lt_of_card hAlt) hsuppG' hXA c.card hm
    apply c.notLinked
    refine linkedL_of_clique (G' := G') (A := A) (B := B) ?_ hXA hlink hl
    intro x y hxy
    rcases (hG'adj x y).1 hxy with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2.1, h.2.2⟩
  obtain ⟨A', B', hv, hminB⟩ := exists_min_viol (viol_of_not_massed hG'1 hnot)
  have hv' := hv
  obtain ⟨hAB', hsep', hXA', hord', hρ'⟩ := hv'
  have hB'A : B' ⊆ A := hAB' ▸ subset_union_right
  have hA'A : A' ⊆ A := hAB' ▸ subset_union_left
  have hBA'ne : (B' \ A').Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, rho_empty] at hρ'
    simp at hρ'
  have hSAB : A ∩ B ⊆ A' ∨ A ∩ B ⊆ B' := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨s1, hs1S, hs1A'⟩ := not_subset.1 hcon.1
    obtain ⟨s2, hs2S, hs2B'⟩ := not_subset.1 hcon.2
    have hs1 : s1 ∈ B' := by
      have := hAB' ▸ (mem_inter.1 hs1S).1
      rw [mem_union] at this
      tauto
    have hs2 : s2 ∈ A' := by
      have := hAB' ▸ (mem_inter.1 hs2S).1
      rw [mem_union] at this
      tauto
    have hne : s1 ≠ s2 := by rintro rfl; exact hs1A' hs2
    rcases hsep' s1 s2 ((hG'adj s1 s2).2 (Or.inr ⟨hne, hs1S, hs2S⟩)) with h | h
    · exact hs1A' h.1
    · exact hs2B' h.2
  rcases hSAB with hSA' | hSB'
  · have hsepG : IsSep G (A' ∪ B) B' := by
      intro x y hxy
      rcases hsep x y hxy with h | h
      · rcases hsep' x y ((hG'adj x y).2 (Or.inl ⟨hxy, h.1, h.2⟩)) with h' | h'
        · exact Or.inl ⟨mem_union_left _ h'.1, mem_union_left _ h'.2⟩
        · exact Or.inr h'
      · exact Or.inl ⟨mem_union_right _ h.1, mem_union_right _ h.2⟩
    have hunion : (A' ∪ B) ∪ B' = W := by
      rw [← hAB, ← hAB']
      try (ext x; simp only [mem_union]; tauto)
    have hint : (A' ∪ B) ∩ B' ⊆ A' ∩ B' := by
      intro x hx
      rw [mem_inter, mem_union] at hx
      rcases hx.1 with h | h
      · exact mem_inter.2 ⟨h, hx.2⟩
      · exact mem_inter.2 ⟨hSA' (mem_inter.2 ⟨hB'A hx.2, h⟩), hx.2⟩
    have hdiff : B' \ (A' ∪ B) = B' \ A' := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inl h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h => ?_⟩
        rcases h with h | h
        · exact h2 h
        · exact h2 (hSA' (mem_inter.2 ⟨hB'A h1, h⟩))
    have hρeq : rho G (B' \ A') = rho G' (B' \ A') := by
      apply rho_congr
      intro x y hx
      rw [mem_sdiff] at hx
      have hxA : x ∈ A := hB'A hx.1
      have hxS : x ∉ A ∩ B := fun h => hx.2 (hSA' h)
      have hxB : x ∉ B := fun h => hxS (mem_inter.2 ⟨hxA, h⟩)
      rw [hG'adj]
      constructor
      · intro h
        rcases hsep x y h with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact absurd h'.1 hxB
      · rintro (h | h)
        · exact h.1
        · exact absurd h.2.1 hxS
    have := c.massed.2 (A' ∪ B) B' hunion hsepG (hXA'.trans subset_union_left)
      (lt_of_le_of_lt (card_le_card hint) hord')
    rw [hdiff, hρeq] at this
    omega
  · have hm := massed_of_min_viol hv hminB
    have hl := c.ih (rs G' B') B' (A' ∩ B')
      (meas_lt_of_card (lt_of_le_of_lt (card_le_card hB'A) hAlt)) (fun x y h => h.2.1)
      inter_subset_right (by have := c.card; omega) hm
    have hB'B : B' ∩ B = A ∩ B := by
      ext x
      simp only [mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨hB'A h1, h2⟩
      · intro h; exact ⟨hSB' (mem_inter.2 h), h.2⟩
    have hl2 : LinkedL (rs G (B ∪ B')) (A' ∩ B') := by
      refine linkedL_of_clique (G := rs G (B ∪ B')) (G' := rs G' B') (A := B') (B := B) ?_
        inter_subset_right ?_ hl
      · intro x y hxy
        obtain ⟨hxy', hx, hy⟩ := hxy
        rcases (hG'adj x y).1 hxy' with h | h
        · exact Or.inl ⟨⟨h.1, mem_union_right _ hx, mem_union_right _ hy⟩, hx, hy⟩
        · right
          rw [hB'B]
          exact ⟨h.2.1, h.2.2⟩
      · rw [rs_rs_of_subset' G subset_union_left, hB'B]
        exact hlink
    have hinter : A' ∩ (B ∪ B') = A' ∩ B' := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨h1, hSB' (mem_inter.2 ⟨hA'A h1, h2⟩)⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
    have hrig : IsRigid G W X A' (B ∪ B') := by
      refine ⟨?_, ?_, hXA', ?_, ?_⟩
      · rw [← hAB, ← hAB']
        try (ext x; simp only [mem_union]; tauto)
      · intro x y hxy
        rcases hsep x y hxy with h | h
        · rcases hsep' x y ((hG'adj x y).2 (Or.inl ⟨hxy, h.1, h.2⟩)) with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨mem_union_right _ h'.1, mem_union_right _ h'.2⟩
        · exact Or.inr ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩
      · obtain ⟨b, hb⟩ := hBA
        rw [mem_sdiff] at hb
        exact ⟨b, mem_sdiff.2 ⟨mem_union_left _ hb.1, fun h => hb.2 (hA'A h)⟩⟩
      · rw [hinter]
        exact hl2
    have hle := hmin A' (B ∪ B') hrig (by rw [hinter]; exact hord')
    have hA'ne : A' ≠ A := by
      intro h
      obtain ⟨b, hb⟩ := hBA'ne
      rw [mem_sdiff] at hb
      exact hb.2 (h ▸ hB'A hb.1)
    have := card_lt_card (ssubset_of_subset_of_ne hA'A hA'ne)
    omega

/-- **Claim 2.1.** No rigid separation of order less than `|X|`. -/
theorem Ctx.no_rigid_lt (c : Ctx α k G W X) {A B : Finset V} (hr : IsRigid G W X A B)
    (hord : (A ∩ B).card < X.card) : False := by
  obtain ⟨p, hp, hmin⟩ := exists_min_image (univ.filter fun p : Finset V × Finset V =>
    IsRigid G W X p.1 p.2 ∧ (p.1 ∩ p.2).card < X.card) (fun p => p.1.card)
    ⟨(A, B), mem_filter.2 ⟨mem_univ _, hr, hord⟩⟩
  rw [mem_filter] at hp
  exact c.no_rigid_lt_aux hp.2.1 hp.2.2
    (fun A' B' h1 h2 => hmin (A', B') (mem_filter.2 ⟨mem_univ _, h1, h2⟩))

/-- **Claims 2.1 and 2.2.** No rigid separation of order at most `|X|`. -/
theorem Ctx.no_rigid_le (c : Ctx α k G W X) {A B : Finset V} (hr : IsRigid G W X A B)
    (hord : (A ∩ B).card ≤ X.card) : False := by
  rcases lt_or_eq_of_le hord with h | h
  · exact c.no_rigid_lt hr h
  obtain ⟨hAB, hsep, hXA, hBA, hlink⟩ := hr
  rcases fan_or_rigid hsep hXA (fun Zt hZt _ => hlink.anti hZt) with hl |
    ⟨A', B', hsep', hAB', hXA', hA'A, hBB', hord', hl'⟩
  · exact c.notLinked hl
  · refine c.no_rigid_lt (A := A') (B := B') ⟨hAB'.trans hAB, hsep', hXA', ?_, hl'⟩ hord'
    obtain ⟨b, hb⟩ := hBA
    rw [mem_sdiff] at hb
    exact ⟨b, mem_sdiff.2 ⟨hBB' hb.1, fun h => hb.2 (hA'A h)⟩⟩

/-! ### Condition (7): non-adjacent pairs of `X` -/

theorem eIn_lt_of {G G' : SimpleGraph V} {X : Finset V} (hle : G ≤ G') {e : Sym2 V}
    (he : e ∈ G'.edgeSet) (hne : e ∉ G.edgeSet) (hX : ∀ y ∈ e, y ∈ X) : eIn G X < eIn G' X := by
  unfold eIn
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨e, by simp only [mem_filter, mem_univ, true_and]; exact ⟨he, hX⟩, by simp [hne]⟩
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact ⟨SimpleGraph.edgeSet_mono hle hf.1, hf.2⟩

theorem Ctx.exists_bad (c : Ctx α k G W X) : ∃ (n : ℕ) (I : Finset (Fin n)) (s t : Fin n → V),
    (∀ i ∈ I, s i ∈ X ∧ t i ∈ X) ∧ Dist I s t ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ G.Adj x y →
      ∃ i ∈ I, (s i = x ∧ t i = y) ∨ (s i = y ∧ t i = x) := by
  have h := c.notLinked
  unfold LinkedL at h
  push_neg at h
  obtain ⟨n, I, s, t, hXI, hD, hP⟩ := h
  refine ⟨n, I, s, t, hXI, hD, ?_⟩
  intro x hx y hy hxy hadj
  by_contra hno
  set Gp : SimpleGraph V := G ⊔ SimpleGraph.edge x y with hGp
  have hsupp : Supp Gp W := by
    intro a b hab
    rcases hab with hab | hab
    · exact c.supp.left hab
    · rw [SimpleGraph.edge_adj] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c.sub hx
      · exact c.sub hy
  have hρ : ∀ T : Finset V, Disjoint T X → rho Gp T = rho G T := by
    intro T hT
    apply rho_congr
    intro a b ha
    have haX : a ∉ X := Finset.disjoint_left.1 hT ha
    simp only [hGp, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hx haX
        · exact absurd hy haX
    · exact fun h => Or.inl h
  have hdisj : ∀ A B : Finset V, X ⊆ A → Disjoint (B \ A) X := fun A B hXA => by
    rw [Finset.disjoint_left]
    intro a ha haX
    exact (mem_sdiff.1 ha).2 (hXA haX)
  have hWX : Disjoint (W \ X) X := by
    rw [Finset.disjoint_left]
    intro a ha
    exact (mem_sdiff.1 ha).2
  have hmeas : meas Gp W X < meas G W X := by
    apply meas_lt_of_eIn (hρ _ hWX)
    refine eIn_lt_of le_sup_left (e := s(x, y)) ?_ (by simpa using hadj) ?_
    · rw [SimpleGraph.mem_edgeSet]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
    · intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hx
      · exact hy
  have hmassed : MassedW Gp W X (α * k) := by
    refine ⟨by rw [hρ _ hWX]; exact c.massed.1, ?_⟩
    intro A B hAB hsep hXA hord
    rw [hρ _ (hdisj A B hXA)]
    exact c.massed.2 A B hAB (fun a b hab => hsep a b (Or.inl hab)) hXA hord
  have hl := c.ih Gp W X hmeas hsupp c.sub c.card hmassed
  obtain ⟨P, hP'⟩ := hl n I s t hXI hD
  exact hP P (hP'.of_sup_edge hx hy (fun i hi h => hno ⟨i, hi, h⟩))

/-! ### Claim 2.3 -/

/-- Condition (2) holds after contracting `uv` (`u ∉ X`). -/
theorem Ctx.contr_cond2 (c : Ctx α k G W X) {u v : V} (huv : G.Adj u v) (huX : u ∉ X) :
    ∀ A B, A ∪ B = W.erase u → IsSep (contr G u v) A B → X ⊆ A → (A ∩ B).card < X.card →
      rho (contr G u v) (B \ A) ≤ α * k * (B \ A).card := by
  set G' := contr G u v with hG'
  have huW : u ∈ W := c.supp.left huv
  have hvW : v ∈ W := c.supp.right huv
  have hvu : v ≠ u := (G.ne_of_adj huv).symm
  by_contra hcon
  push_neg at hcon
  obtain ⟨A, B, hv, hmin⟩ := exists_min_viol (W0 := W.erase u) (H := G') (X := X)
    (lam := α * k) (by
      obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := hcon
      exact ⟨A, B, h1, h2, h3, h4, h5⟩)
  have hv' := hv
  obtain ⟨hAB, hsep, hXA, hord, hρ⟩ := hv'
  have hvAB : v ∈ A ∪ B := hAB ▸ mem_erase.2 ⟨hvu, hvW⟩
  have huA : u ∉ A := fun h => (mem_erase.1 (hAB ▸ mem_union_left _ h)).1 rfl
  have huB : u ∉ B := fun h => (mem_erase.1 (hAB ▸ mem_union_right _ h)).1 rfl
  have hBAne : (B \ A).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, rho_empty] at hρ
    simp at hρ
  -- G-edges not at `u` are G'-edges
  have hG'of : ∀ x y, G.Adj x y → x ≠ u → y ≠ u → G'.Adj x y := fun x y h hx hy =>
    contr_adj.2 ⟨hx, hy, G.ne_of_adj h, Or.inl h⟩
  have hvy : ∀ y, G.Adj u y → y ≠ v → G'.Adj v y := fun y h hyv =>
    contr_adj.2 ⟨hvu, (G.ne_of_adj h).symm, hyv.symm, Or.inr (Or.inl ⟨rfl, h⟩)⟩
  have hunion : ∀ A' B' : Finset V, A ∪ B ⊆ A' ∪ B' → A' ∪ B' ⊆ W → u ∈ A' ∪ B' →
      A' ∪ B' = W := by
    intro A' B' h1 h2 h3
    refine subset_antisymm h2 ?_
    intro x hx
    by_cases hxu : x = u
    · rw [hxu]; exact h3
    · exact h1 (hAB ▸ mem_erase.2 ⟨hxu, hx⟩)
  have hABW : A ∪ B ⊆ W := hAB ▸ erase_subset u W
  by_cases hvA : v ∈ A
  · by_cases hvB : v ∈ B
    · -- v ∈ A ∩ B: the separation (A + u, B + u) of `G`
      set A' := insert u A
      set B' := insert u B
      have hsepG : IsSep G A' B' := by
        intro x y hxy
        by_cases hx : x = u
        · subst hx
          by_cases hy : y = v
          · subst hy
            exact Or.inl ⟨mem_insert_self _ _, mem_insert_of_mem hvA⟩
          · rcases hsep v y (hvy y hxy hy) with h | h
            · exact Or.inl ⟨mem_insert_self _ _, mem_insert_of_mem h.2⟩
            · exact Or.inr ⟨mem_insert_self _ _, mem_insert_of_mem h.2⟩
        by_cases hy : y = u
        · subst hy
          by_cases hx' : x = v
          · subst hx'
            exact Or.inl ⟨mem_insert_of_mem hvA, mem_insert_self _ _⟩
          · rcases hsep v x (hvy x hxy.symm hx') with h | h
            · exact Or.inl ⟨mem_insert_of_mem h.2, mem_insert_self _ _⟩
            · exact Or.inr ⟨mem_insert_of_mem h.2, mem_insert_self _ _⟩
        rcases hsep x y (hG'of x y hxy hx hy) with h | h
        · exact Or.inl ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2⟩
        · exact Or.inr ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2⟩
      have hAB' : A' ∪ B' = W := by
        refine hunion A' B' (union_subset_union (subset_insert _ _) (subset_insert _ _)) ?_
          (mem_union_left _ (mem_insert_self _ _))
        rw [union_subset_iff]
        exact ⟨insert_subset huW (subset_union_left.trans hABW),
          insert_subset huW (subset_union_right.trans hABW)⟩
      have hint : A' ∩ B' = insert u (A ∩ B) := by
        ext x; simp only [A', B', mem_inter, mem_insert]; tauto
      have hord' : (A' ∩ B').card ≤ X.card := by
        rw [hint, card_insert_of_notMem (fun h => huA (mem_inter.1 h).1)]
        omega
      have hdiff : B' \ A' = B \ A := by
        ext x; simp only [A', B', mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) h2
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨Or.inr h1, ?_⟩
          rintro (h | h)
          · exact huB (h ▸ h1)
          · exact h2 h
      have hρG : α * k * (B' \ A').card < rho G (B' \ A') := by
        rw [hdiff]
        exact hρ.trans_le (rho_contr_le (fun h => huB (mem_sdiff.1 h).1)
          (fun h => (mem_sdiff.1 h).2 hvA))
      have hXA' : X ⊆ A' := hXA.trans (subset_insert _ _)
      have hm := c.massed_restrict hAB' hsepG hXA' hord' hρG
      have hBlt : B'.card < W.card := by
        apply card_lt_card
        refine ssubset_of_subset_of_ne (hAB' ▸ subset_union_right) ?_
        intro hBW
        have hA'B' : A' ⊆ A' ∩ B' := fun x hx =>
          mem_inter.2 ⟨hx, hBW ▸ hAB' ▸ mem_union_left _ hx⟩
        have hXeq : X = A' := eq_of_subset_of_card_le hXA'
          ((card_le_card hA'B').trans hord')
        exact huX (hXeq ▸ mem_insert_self u A)
      have hl := c.ih (rs G B') B' (A' ∩ B') (meas_lt_of_card hBlt) (fun x y h => h.2.1)
        inter_subset_right (hord'.trans c.card) hm
      refine c.no_rigid_le (A := A') (B := B') ⟨hAB', hsepG, hXA', ?_, hl⟩ hord'
      rw [hdiff]
      exact hBAne
    · -- v ∈ A − B: the separation (A + u, B) of `G` violates (2)
      set A' := insert u A
      have hsepG : IsSep G A' B := by
        intro x y hxy
        by_cases hx : x = u
        · subst hx
          by_cases hy : y = v
          · subst hy
            exact Or.inl ⟨mem_insert_self _ _, mem_insert_of_mem hvA⟩
          · rcases hsep v y (hvy y hxy hy) with h | h
            · exact Or.inl ⟨mem_insert_self _ _, mem_insert_of_mem h.2⟩
            · exact absurd h.1 hvB
        by_cases hy : y = u
        · subst hy
          by_cases hx' : x = v
          · subst hx'
            exact Or.inl ⟨mem_insert_of_mem hvA, mem_insert_self _ _⟩
          · rcases hsep v x (hvy x hxy.symm hx') with h | h
            · exact Or.inl ⟨mem_insert_of_mem h.2, mem_insert_self _ _⟩
            · exact absurd h.1 hvB
        rcases hsep x y (hG'of x y hxy hx hy) with h | h
        · exact Or.inl ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2⟩
        · exact Or.inr h
      have hAB' : A' ∪ B = W := by
        refine hunion A' B (union_subset_union (subset_insert _ _) subset_rfl) ?_
          (mem_union_left _ (mem_insert_self _ _))
        rw [union_subset_iff]
        exact ⟨insert_subset huW (subset_union_left.trans hABW), subset_union_right.trans hABW⟩
      have hint : A' ∩ B = A ∩ B := by
        ext x; simp only [A', mem_inter, mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (h1 ▸ h2) huB
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      have hdiff : B \ A' = B \ A := by
        ext x; simp only [A', mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rintro (h | h)
          · exact huB (h ▸ h1)
          · exact h2 h
      have := c.massed.2 A' B hAB' hsepG (hXA.trans (subset_insert _ _)) (by rw [hint]; exact hord)
      rw [hdiff] at this
      have h' := hρ.trans_le (rho_contr_le (G := G) (u := u) (v := v)
        (fun h => huB (mem_sdiff.1 h).1) (fun h => (mem_sdiff.1 h).2 hvA))
      omega
  · have hvB : v ∈ B := (mem_union.1 hvAB).resolve_left hvA
    -- v ∈ B − A: the separation (A, B + u) is rigid
    set B' := insert u B
    have hsepG : IsSep G A B' := by
      intro x y hxy
      by_cases hx : x = u
      · subst hx
        by_cases hy : y = v
        · subst hy
          exact Or.inr ⟨mem_insert_self _ _, mem_insert_of_mem hvB⟩
        · rcases hsep v y (hvy y hxy hy) with h | h
          · exact absurd h.1 hvA
          · exact Or.inr ⟨mem_insert_self _ _, mem_insert_of_mem h.2⟩
      by_cases hy : y = u
      · subst hy
        by_cases hx' : x = v
        · subst hx'
          exact Or.inr ⟨mem_insert_of_mem hvB, mem_insert_self _ _⟩
        · rcases hsep v x (hvy x hxy.symm hx') with h | h
          · exact absurd h.1 hvA
          · exact Or.inr ⟨mem_insert_of_mem h.2, mem_insert_self _ _⟩
      rcases hsep x y (hG'of x y hxy hx hy) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2⟩
    have hAB' : A ∪ B' = W := by
      refine hunion A B' (union_subset_union subset_rfl (subset_insert _ _)) ?_
        (mem_union_right _ (mem_insert_self _ _))
      rw [union_subset_iff]
      exact ⟨subset_union_left.trans hABW, insert_subset huW (subset_union_right.trans hABW)⟩
    have hint : A ∩ B' = A ∩ B := by
      ext x; simp only [B', mem_inter, mem_insert]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd (h2 ▸ h1) huA
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
    have hm := massed_of_min_viol hv hmin
    have hBlt : B.card < W.card :=
      lt_of_le_of_lt (card_le_card (hAB ▸ subset_union_right)) (card_erase_lt_of_mem huW)
    have hl := c.ih (rs G' B) B (A ∩ B) (meas_lt_of_card hBlt) (fun x y h => h.2.1)
      inter_subset_right (by have := c.card; omega) hm
    have hl2 : LinkedL (rs G B') (A ∩ B) := by
      refine linkedL_of_contract (G' := rs G' B) (u := u) (v := v) ?_
        ⟨huv, mem_insert_self _ _, mem_insert_of_mem hvB⟩ (fun h => huA (mem_inter.1 h).1) hl
      intro x y hxy
      obtain ⟨hxy', hx, hy⟩ := hxy
      obtain ⟨hxu, -, -, h⟩ := contr_adj.1 hxy'
      refine ⟨hxu, ?_⟩
      rcases h with h | ⟨hxv, h⟩ | ⟨hyv, h⟩
      · exact Or.inl ⟨h, mem_insert_of_mem hx, mem_insert_of_mem hy⟩
      · exact Or.inr (Or.inl ⟨hxv, h, mem_insert_self _ _, mem_insert_of_mem hy⟩)
      · exact Or.inr (Or.inr ⟨hyv, h, mem_insert_self _ _, mem_insert_of_mem hx⟩)
    refine c.no_rigid_lt (A := A) (B := B') ⟨hAB', hsepG, hXA, ?_, by rw [hint]; exact hl2⟩
      (by rw [hint]; exact hord)
    exact ⟨u, mem_sdiff.2 ⟨mem_insert_self _ _, huA⟩⟩


theorem dset_card_le_one {n : ℕ} {I : Finset (Fin n)} {s t : Fin n → V} (hD : Dist I s t)
    (hbad : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ G.Adj x y →
      ∃ i ∈ I, (s i = x ∧ t i = y) ∨ (s i = y ∧ t i = x)) (u v : V) :
    (dset G X u v).card ≤ 1 := by
  unfold dset
  split_ifs with hvX
  · rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_inter, mem_nb] at ha hb
    obtain ⟨i, hi, hia⟩ := hbad v hvX a ha.1.2 ha.2.1.symm ha.2.2
    obtain ⟨j, hj, hjb⟩ := hbad v hvX b hb.1.2 hb.2.1.symm hb.2.2
    have d := hD i hi j hj
    have d' := hD j hj i hi
    by_cases hij : i = j
    · subst hij
      rcases hia with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [← h2, ← h4]
      · exact absurd (h1.trans h4.symm) d.1
      · exact absurd (h3.trans h2.symm) d.1
      · rw [← h1, ← h3]
    · have hne := d.2 hij
      rcases hia with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact absurd (h1.trans h3.symm) hne.1
      · exact absurd (h1.trans h4.symm) d.1
      · exact absurd (h3.trans h2.symm) d'.1
      · exact absurd (h2.trans h4.symm) hne.2
  · simp

theorem arith_common {L m ρ ρ' c d : ℕ} (hm : L * (m + 1) < ρ) (h1 : ρ' ≤ L * m)
    (hc : ρ ≤ ρ' + (1 + (c + d))) (hd : d ≤ 1) : L ≤ c + 1 := by
  rw [mul_add, mul_one] at hm
  generalize L * m = P at hm h1
  omega

/-- **Claim 2.3** (repaired): adjacent `u, v` with `u ∉ X` have at least `αk − 1` common
neighbours. -/
theorem Ctx.common_nbrs (c : Ctx α k G W X) {u v : V} (huv : G.Adj u v) (huX : u ∉ X) :
    α * k ≤ (nb G u ∩ nb G v).card + 1 := by
  obtain ⟨n, I, s, t, -, hD, hbad⟩ := c.exists_bad
  have huW : u ∈ W := c.supp.left huv
  have hvW : v ∈ W := c.supp.right huv
  have hsupp' : Supp (contr G u v) (W.erase u) := by
    intro x y hxy
    obtain ⟨hxu, -, -, h⟩ := contr_adj.1 hxy
    refine mem_erase.2 ⟨hxu, ?_⟩
    rcases h with h | ⟨hxv, -⟩ | ⟨-, h⟩
    · exact c.supp.left h
    · rw [hxv]; exact hvW
    · exact c.supp.right h
  have hXW' : X ⊆ W.erase u := fun x hx => mem_erase.2 ⟨fun h => huX (h ▸ hx), c.sub hx⟩
  have hnot : ¬ MassedW (contr G u v) (W.erase u) X (α * k) := by
    intro hm
    exact c.notLinked (linkedL_of_contract
      (fun x y hxy => ⟨(contr_adj.1 hxy).1, (contr_adj.1 hxy).2.2.2⟩) huv huX
      (c.ih _ _ X (meas_lt_of_card (card_erase_lt_of_mem huW)) hsupp' hXW' c.card hm))
  have h1 : rho (contr G u v) (W.erase u \ X) ≤ α * k * (W.erase u \ X).card := by
    by_contra h
    push_neg at h
    exact hnot ⟨h, c.contr_cond2 huv huX⟩
  have hc := rho_le_rho_contr c.supp huv huX
  have hd := dset_card_le_one hD hbad u v
  have hm := c.massed.1
  have hcard : (W.erase u \ X).card + 1 = (W \ X).card := by
    have e : W.erase u \ X = (W \ X).erase u := by
      ext x; simp only [mem_sdiff, mem_erase]; tauto
    rw [e, card_erase_add_one (mem_sdiff.2 ⟨huW, huX⟩)]
  rw [← hcard] at hm
  exact arith_common hm h1 hc hd

theorem Ctx.common_nbrs' (c : Ctx α k G W X) {u v : V} (huv : G.Adj u v) (h : u ∉ X ∨ v ∉ X) :
    α * k ≤ (nb G u ∩ nb G v).card + 1 := by
  rcases h with h | h
  · exact c.common_nbrs huv h
  · rw [inter_comm]
    exact c.common_nbrs huv.symm h

/-! ### Claim 2.4 -/

theorem Ctx.two_le_card (c : Ctx α k G W X) : 2 ≤ X.card := by
  by_contra h
  exact c.notLinked (linkedL_of_card_le_one G (by omega))

/-- Vertices outside `X` are not isolated. -/
theorem Ctx.no_isolated (c : Ctx α k G W X) {w : V} (hw : w ∈ W) (hwX : w ∉ X) :
    ∃ y, G.Adj w y := by
  by_contra hno
  push_neg at hno
  have hsupp' : Supp G (W.erase w) := fun x y hxy =>
    mem_erase.2 ⟨fun h => hno y (h ▸ hxy), c.supp.left hxy⟩
  have hXW' : X ⊆ W.erase w := fun x hx => mem_erase.2 ⟨fun h => hwX (h ▸ hx), c.sub hx⟩
  have hρ : ∀ T, rho G (T.erase w) = rho G T := by
    intro T
    apply le_antisymm (rho_mono le_rfl (erase_subset _ _))
    apply rho_le_of_subset
    intro x y hxy hT
    refine ⟨hxy, ?_⟩
    have hx : x ≠ w := fun h => hno y (h ▸ hxy)
    have hy : y ≠ w := fun h => hno x (h ▸ hxy.symm)
    rcases hT with h | h
    · exact Or.inl (mem_erase.2 ⟨hx, h⟩)
    · exact Or.inr (mem_erase.2 ⟨hy, h⟩)
  have hm : MassedW G (W.erase w) X (α * k) := by
    refine ⟨?_, ?_⟩
    · have e : W.erase w \ X = (W \ X).erase w := by
        ext x; simp only [mem_sdiff, mem_erase]; tauto
      rw [e, hρ]
      calc α * k * ((W \ X).erase w).card ≤ α * k * (W \ X).card :=
            Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))
        _ < _ := c.massed.1
    · intro A B hAB hsep hXA hord
      have hwB : w ∉ B := fun h => (mem_erase.1 (hAB ▸ mem_union_right _ h)).1 rfl
      have hint : insert w A ∩ B = A ∩ B := by
        ext x; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (h1 ▸ h2) hwB
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      have hdiff : B \ insert w A = B \ A := by
        ext x; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rintro (h | h)
          · exact hwB (h ▸ h1)
          · exact h2 h
      have := c.massed.2 (insert w A) B (by rw [insert_union, hAB, insert_erase hw])
        (fun x y hxy => (hsep x y hxy).imp
          (fun h => ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2⟩) id)
        (hXA.trans (subset_insert _ _)) (by rw [hint]; exact hord)
      rwa [hdiff] at this
  exact c.notLinked (c.ih G (W.erase w) X (meas_lt_of_card (card_erase_lt_of_mem hw)) hsupp'
    hXW' c.card hm)

/-- Deleting an edge shows `ρ(W − X) ≤ αk |W − X| + 1`. -/
theorem Ctx.rho_le (c : Ctx α k G W X) (hα : 3 ≤ α) :
    rho G (W \ X) ≤ α * k * (W \ X).card + 1 := by
  obtain ⟨u, hu, y, huy⟩ := exists_adj_of_rho_pos (lt_of_le_of_lt (Nat.zero_le _) c.massed.1)
  have hdel := rho_deleteEdge (Y := W \ X) huy (Or.inl hu)
  set Gm : SimpleGraph V := G.deleteEdges {s(u, y)} with hGm
  have hle : Gm ≤ G := SimpleGraph.deleteEdges_le _
  have hsupp' : Supp Gm W := fun a b h => c.supp.left (hle h)
  have hnot : ¬ MassedW Gm W X (α * k) := fun hm =>
    c.notLinked ((c.ih Gm W X (meas_lt_of_rho (by omega)) hsupp' c.sub c.card hm).mono hle)
  by_contra hcon
  push_neg at hcon
  apply hnot
  refine ⟨by omega, ?_⟩
  intro A B hAB hsep hXA hord
  by_cases hsepG : IsSep G A B
  · exact (rho_mono hle le_rfl).trans (c.massed.2 A B hAB hsepG hXA hord)
  · exfalso
    have huX : u ∉ X := (mem_sdiff.1 hu).2
    have hcross : ¬ (u ∈ A ∧ y ∈ A) ∧ ¬ (u ∈ B ∧ y ∈ B) := by
      unfold IsSep at hsepG
      push_neg at hsepG
      obtain ⟨a, b, hab, h1, h2⟩ := hsepG
      have he : s(a, b) = s(u, y) := by
        by_contra hne
        have : Gm.Adj a b := by
          rw [hGm, SimpleGraph.deleteEdges_adj]
          exact ⟨hab, by simpa using hne⟩
        rcases hsep a b this with h | h
        · exact h1 h.1 h.2
        · exact h2 h.1 h.2
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h => h1 h.1 h.2, fun h => h2 h.1 h.2⟩
      · exact ⟨fun h => h1 h.2 h.1, fun h => h2 h.2 h.1⟩
    have hsubAB : nb G u ∩ nb G y ⊆ A ∩ B := by
      intro w hw
      simp only [mem_inter, mem_nb] at hw
      have hwy : w ≠ y := fun h => G.loopless.irrefl y (h ▸ hw.2)
      have hwu : w ≠ u := fun h => G.loopless.irrefl u (h ▸ hw.1)
      have h1 : Gm.Adj u w := by
        rw [hGm, SimpleGraph.deleteEdges_adj]
        refine ⟨hw.1, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hwy h
        · exact G.ne_of_adj huy h
      have h2 : Gm.Adj w y := by
        rw [hGm, SimpleGraph.deleteEdges_adj]
        refine ⟨hw.2.symm, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact hwu h
        · exact hwy h
      rcases hsep u w h1 with ha | ha <;> rcases hsep w y h2 with hb | hb
      · exact absurd ⟨ha.1, hb.2⟩ hcross.1
      · exact mem_inter.2 ⟨ha.2, hb.1⟩
      · exact mem_inter.2 ⟨hb.1, ha.2⟩
      · exact absurd ⟨ha.1, hb.2⟩ hcross.2
    have hcn := c.common_nbrs huy huX
    have := card_le_card hsubAB
    have h3 : 3 * k ≤ α * k := Nat.mul_le_mul_right k hα
    have := c.card
    have hk : 1 ≤ k := by
      by_contra h
      have := c.two_le_card
      omega
    omega

/-- Every `x ∈ X` has at least two neighbours outside `X`. -/
theorem Ctx.nbr_out (c : Ctx α k G W X) (hα : 3 ≤ α) {x : V} (hx : x ∈ X) :
    2 ≤ (nb G x ∩ (W \ X)).card := by
  have hex : ∃ w ∈ W \ X, G.Adj x w := by
    by_contra hno
    push_neg at hno
    have hxW := c.sub hx
    have hsep : IsSep G X (W.erase x) := by
      intro a b hab
      by_cases ha : a = x
      · subst ha
        left
        refine ⟨hx, ?_⟩
        by_contra hb
        exact hno b (mem_sdiff.2 ⟨c.supp.right hab, hb⟩) hab
      by_cases hb : b = x
      · subst hb
        left
        refine ⟨?_, hx⟩
        by_contra ha'
        exact hno a (mem_sdiff.2 ⟨c.supp.left hab, ha'⟩) hab.symm
      right
      exact ⟨mem_erase.2 ⟨ha, c.supp.left hab⟩, mem_erase.2 ⟨hb, c.supp.right hab⟩⟩
    have hint : X ∩ W.erase x = X.erase x := by
      ext a; simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, c.sub h2⟩
    have hdiff : W.erase x \ X = W \ X := by
      ext a; simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => h2 (h ▸ hx), h1⟩, h2⟩
    have hU : X ∪ W.erase x = W := by
      ext a
      simp only [mem_union, mem_erase]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact c.sub h
        · exact h
      · intro h
        by_cases hax : a = x
        · exact Or.inl (hax ▸ hx)
        · exact Or.inr ⟨hax, h⟩
    have := c.massed.2 X (W.erase x) hU hsep
      subset_rfl (by rw [hint]; exact card_erase_lt_of_mem hx)
    rw [hdiff] at this
    have := c.massed.1
    omega
  obtain ⟨w, hw, hxw⟩ := hex
  have hcn := c.common_nbrs hxw.symm (mem_sdiff.1 hw).2
  set C := nb G w ∩ nb G x
  have hsub : insert w (C \ X) ⊆ nb G x ∩ (W \ X) := by
    intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · exact mem_inter.2 ⟨mem_nb.2 hxw, hw⟩
    · simp only [C, mem_sdiff, mem_inter, mem_nb] at ha
      exact mem_inter.2 ⟨mem_nb.2 ha.1.2, mem_sdiff.2 ⟨c.supp.right ha.1.1, ha.2⟩⟩
  have hwC : w ∉ C \ X := by
    simp only [C, mem_sdiff, mem_inter, mem_nb]
    exact fun h => G.loopless.irrefl w h.1.1
  have hCX : (C ∩ X).card ≤ X.card - 1 := by
    have : C ∩ X ⊆ X.erase x := by
      intro a ha
      simp only [C, mem_inter, mem_nb] at ha
      exact mem_erase.2 ⟨fun h => G.loopless.irrefl x (h ▸ ha.1.2), ha.2⟩
    exact (card_le_card this).trans (by rw [card_erase_of_mem hx])
  have hsplit := card_sdiff_add_card_inter C X
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem hwC] at h1
  have h3 : 3 * k ≤ α * k := Nat.mul_le_mul_right k hα
  have := c.card
  have := card_pos.2 ⟨x, hx⟩
  omega

/-- **Claim 2.4.** Some vertex of `W − X` has degree less than `2αk`. -/
theorem Ctx.exists_small_deg (c : Ctx α k G W X) (hα : 3 ≤ α) :
    ∃ w ∈ W \ X, (nb G w).card < 2 * (α * k) := by
  by_contra hno
  push_neg at hno
  have hsum := sum_deg_le_two_rho G (W \ X) W
  have hWWX : W \ (W \ X) = X := Finset.sdiff_sdiff_eq_self c.sub
  rw [hWWX] at hsum
  have h1 : (W \ X).card * (2 * (α * k)) ≤ ∑ y ∈ W \ X, (nb G y).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum hno
  have h2 : X.card * 2 ≤ ∑ x ∈ X, (nb G x ∩ (W \ X)).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => c.nbr_out hα hx
  have h3 := c.rho_le hα
  have h4 := c.two_le_card
  have e : (W \ X).card * (2 * (α * k)) = 2 * (α * k * (W \ X).card) := by ring
  rw [e] at h1
  generalize α * k * (W \ X).card = P at h1 h3
  omega

/-! ### Theorem 1.4 ⇒ Theorem 1.1 -/

/-- The conclusion of Theorems 1.5/1.6: nonempty graphs of minimum degree `≥ αk` on at most `2αk`
vertices contain a set `U'` of at least `2k` vertices such that `(H[U'], Z)` is linked for every `Z ⊆ U'`
with `|Z| ≤ 2k`. -/
def DenseProp (α k : ℕ) (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (H : SimpleGraph V) (U : Finset V), U.Nonempty → (∀ u ∈ U, α * k ≤ (nb H u ∩ U).card) →
    U.card ≤ 2 * (α * k) →
    ∃ U' ⊆ U, 2 * k ≤ U'.card ∧ ∀ Z ⊆ U', Z.card ≤ 2 * k → LinkedL (rs H U') Z

theorem Ctx.false (c : Ctx α k G W X) (hα : 3 ≤ α) (hd : DenseProp α k V) : False := by
  obtain ⟨w, hw, hdeg⟩ := c.exists_small_deg hα
  have hwX : w ∉ X := (mem_sdiff.1 hw).2
  obtain ⟨y0, hy0⟩ := c.no_isolated (mem_sdiff.1 hw).1 hwX
  set U := insert w (nb G w) with hU
  have hUcard : U.card ≤ 2 * (α * k) := (card_insert_le _ _).trans (by omega)
  have hUdeg : ∀ z ∈ U, α * k ≤ (nb G z ∩ U).card := by
    intro z hz
    rcases mem_insert.1 hz with hzw | hz
    · rw [hzw]
      have hcn := c.common_nbrs hy0 hwX
      have hy0n : y0 ∉ nb G w ∩ nb G y0 := by
        simp only [mem_inter, mem_nb]
        exact fun h => G.loopless.irrefl y0 h.2
      calc α * k ≤ (nb G w ∩ nb G y0).card + 1 := hcn
        _ = (insert y0 (nb G w ∩ nb G y0)).card := (card_insert_of_notMem hy0n).symm
        _ ≤ (nb G w ∩ U).card := by
          apply card_le_card
          intro a ha
          rcases mem_insert.1 ha with rfl | ha
          · exact mem_inter.2 ⟨mem_nb.2 hy0, mem_insert_of_mem (mem_nb.2 hy0)⟩
          · exact mem_inter.2 ⟨(mem_inter.1 ha).1, mem_insert_of_mem (mem_inter.1 ha).1⟩
    · have hzw : G.Adj w z := mem_nb.1 hz
      have hcn := c.common_nbrs hzw hwX
      have hwn : w ∉ nb G w ∩ nb G z := by
        simp only [mem_inter, mem_nb]
        exact fun h => G.loopless.irrefl w h.1
      calc α * k ≤ (nb G w ∩ nb G z).card + 1 := hcn
        _ = (insert w (nb G w ∩ nb G z)).card := (card_insert_of_notMem hwn).symm
        _ ≤ (nb G z ∩ U).card := by
          apply card_le_card
          intro a ha
          rcases mem_insert.1 ha with rfl | ha
          · exact mem_inter.2 ⟨mem_nb.2 hzw.symm, mem_insert_self _ _⟩
          · exact mem_inter.2 ⟨(mem_inter.1 ha).2, mem_insert_of_mem (mem_inter.1 ha).1⟩
  obtain ⟨U', hU'U, hU'card, hU'link⟩ := hd G U ⟨w, mem_insert_self _ _⟩ hUdeg hUcard
  have hUW : U ⊆ W := insert_subset (mem_sdiff.1 hw).1 (fun a ha => c.supp.right (mem_nb.1 ha))
  rcases fan_or_rigid (G := G) (A := W) (B := U') (Y := X)
      (fun a b hab => Or.inl ⟨c.supp.left hab, c.supp.right hab⟩) c.sub
      (fun Zt hZt hZc => hU'link Zt (hZt.trans inter_subset_right) (hZc.trans c.card)) with
    hl | ⟨A', B', hsep', hAB', hXA', -, hU'B', hord', hl'⟩
  · exact c.notLinked hl
  · refine c.no_rigid_lt (A := A') (B := B') ⟨?_, hsep', hXA', ?_, hl'⟩ hord'
    · rw [hAB']
      exact union_eq_left.2 (hU'U.trans hUW)
    · by_contra hne
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne
      have hsub : U' ⊆ A' ∩ B' := fun a ha => mem_inter.2 ⟨hne (hU'B' ha), hU'B' ha⟩
      have := card_le_card hsub
      have := c.card
      omega

/-- **Theorem 1.4 ⇒ Theorem 1.1.** For `α ≥ 3`, given the dense-subgraph property for `α` and `k`,
every `αk`-massed `(G[W], X)` with `|X| ≤ 2k` is linked. -/
theorem linkedL_main (α k : ℕ) (hα : 3 ≤ α) (hd : DenseProp α k V) :
    ∀ (G : SimpleGraph V) (W X : Finset V), Supp G W → X ⊆ W → X.card ≤ 2 * k →
      MassedW G W X (α * k) → LinkedL G X := by
  suffices h : ∀ m : ℕ ×ₗ (ℕ ×ₗ ℕ), ∀ (G : SimpleGraph V) (W X : Finset V), meas G W X = m →
      Supp G W → X ⊆ W → X.card ≤ 2 * k → MassedW G W X (α * k) → LinkedL G X from
    fun G W X => h _ G W X rfl
  intro m
  induction m using WellFoundedLT.induction with
  | _ m ih =>
    intro G W X hm hS hXW hXk hM
    by_contra hnl
    have c : Ctx α k G W X := ⟨hS, hXW, hXk, hM, hnl,
      fun G' W' X' hlt => ih _ (hm ▸ hlt) G' W' X' rfl⟩
    exact c.false hα hd

end ThomasWollan
