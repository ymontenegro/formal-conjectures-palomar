/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.SpliceOdd
public import NashWilliams.PairingGraph
public import NashWilliams.Repair

/-!
# The two inductions

The outer induction is on `card V + card E`, and the inner one on the size of `Y`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

@[expose] public section

namespace NashWilliams
open Finset

universe u v

/-- The outer induction hypothesis: all graphs of smaller order have an optimal pairing. -/
def SmallerOptimal (n : ℕ) : Prop :=
  ∀ (W : Type u) (F : Type v) [Fintype W] [Fintype F] [DecidableEq W] (H : Graph W F),
    Fintype.card W + Fintype.card F < n → ∃ p, IsOptimalPairing H p

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]

/-- The pairing glued from optimal pairings of the two contracted graphs, if both sides of the cut
have at least two vertices. -/
theorem exists_spliced (G : Graph V E)
    (ih : SmallerOptimal.{u, v} (Fintype.card V + Fintype.card E)) (X : Finset V)
    (hX : 2 ≤ X.card) (hXc : 2 ≤ Xᶜ.card) :
    ∃ R : V → V, IsOddPairing G R ∧ pairCut R X = (cut G X).card % 2 ∧
      ∀ Z : Finset V, (Z ⊆ X ∨ Z ⊆ Xᶜ) → Feasible G R Z := by
  obtain ⟨P, hP⟩ := ih _ _ (contract G X) (measure_contract_lt hXc)
  obtain ⟨Q, hQ⟩ := ih _ _ (contract G Xᶜ) (measure_contract_compl_lt hX)
  exact ⟨glue X P Q, isOddPairing_glue hP.1 hQ.1, pairCut_glue_self hP.1 hQ.1,
    glue_side_feasible hP hQ⟩

/-- Lemma 8: an even critical cut with at least two vertices on each side gives an optimal pairing.
-/
theorem optimal_of_critical (G : Graph V E)
    (ih : SmallerOptimal.{u, v} (Fintype.card V + Fintype.card E)) (X : Finset V)
    (hX : 2 ≤ X.card) (hXc : 2 ≤ Xᶜ.card) {x y : V} (hx : x ∈ X) (hy : y ∉ X)
    (hcrit : (cut G X).card = localConnectivity G x y) (heven : Even (cut G X).card) :
    ∃ p, IsOptimalPairing G p := by
  obtain ⟨R, hR, hRX, hside⟩ := exists_spliced G ih X hX hXc
  exact ⟨R, even_splice_optimal G X hx hy hcrit heven hR
    (hRX.trans (Nat.even_iff.mp heven)) hside⟩

theorem IsOptimalPairing.toY {G : Graph V E} {p : V → V} (h : IsOptimalPairing G p)
    (Y : Finset V) : IsYOptimalPairing G Y p :=
  ⟨h.1, fun S x hx _ y hy _ => h.2 S x hx y hy⟩

/-- Lemma 11: the case of an edge, not a loop, with both ends outside `Y`. -/
theorem YOptimal_of_outside_edge (G : Graph V E)
    (ih : SmallerOptimal.{u, v} (Fintype.card V + Fintype.card E)) (Y : Finset V) (e : E)
    (hl : G.left e ∉ Y) (hr : G.right e ∉ Y) (hne : G.left e ≠ G.right e) :
    ∃ p, IsYOptimalPairing G Y p := by
  classical
  by_cases h : ∃ S : Finset V, ∃ x ∈ S, x ∈ Y ∧ ∃ y ∉ S, y ∈ Y ∧ e ∈ cut G S ∧
      (cut G S).card = localConnectivity G x y ∧ Even (cut G S).card
  · obtain ⟨S, x, hx, hxY, y, hy, hyY, he, hc, hev⟩ := h
    have hcross : ¬ (G.left e ∈ S ↔ G.right e ∈ S) := (mem_filter.mp he).2
    -- each side has a vertex of `Y` and an end of `e`, which is not in `Y`
    have hex : (∃ a ∈ S, a ∉ Y) ∧ ∃ b ∉ S, b ∉ Y := by
      by_cases hlS : G.left e ∈ S
      · exact ⟨⟨_, hlS, hl⟩, _, fun h => hcross (iff_of_true hlS h), hr⟩
      · exact ⟨⟨G.right e, by_contra fun h => hcross (iff_of_false hlS h), hr⟩, _, hlS, hl⟩
    obtain ⟨⟨a, haS, haY⟩, b, hbS, hbY⟩ := hex
    have h1 : 2 ≤ S.card := one_lt_card.mpr ⟨x, hx, a, haS, by rintro rfl; exact haY hxY⟩
    have h2 : 2 ≤ Sᶜ.card := one_lt_card.mpr
      ⟨y, mem_compl.mpr hy, b, mem_compl.mpr hbS, by rintro rfl; exact hbY hyY⟩
    obtain ⟨p, hp⟩ := optimal_of_critical G ih S h1 h2 hx hy hc hev
    exact ⟨p, hp.toY Y⟩
  · obtain ⟨P, hP⟩ := ih _ _ (G.deleteEdge e)
      (Nat.add_lt_add_left (Fintype.card_subtype_lt (x := e) (by simp)) _)
    refine YOptimal_of_deleteEdge G Y e hne ?_ hP
    intro S x hx hxY y hy hyY he hc
    by_contra hodd
    exact h ⟨S, x, hx, hxY, y, hy, hyY, he, hc, Nat.not_odd_iff_even.mp hodd⟩

/-- Lemma 13: the case of a `Y`-minimal set with at least two vertices on each side. -/
theorem YOptimal_of_nonvertical (G : Graph V E)
    (ih : SmallerOptimal.{u, v} (Fintype.card V + Fintype.card E)) (Y X : Finset V)
    (hind : ∀ e, G.left e ∉ Y → G.right e ∉ Y → G.left e = G.right e)
    (hmin : YMinimal G Y X) (hX : 2 ≤ X.card) (hXc : 2 ≤ Xᶜ.card) :
    ∃ p, IsYOptimalPairing G Y p := by
  rcases Nat.even_or_odd (cut G X).card with hev | hodd
  · obtain ⟨⟨x, hx⟩, y, hy⟩ := hmin.1
    obtain ⟨hxY, hxX⟩ := mem_inter.mp hx
    obtain ⟨hyY, hyX⟩ := mem_sdiff.mp hy
    have hcrit : (cut G X).card = localConnectivity G x y := by
      apply le_antisymm _ (localConnectivity_le_cut G X hxX hyX)
      apply le_localConnectivity G (by rintro rfl; exact hyX hxX)
      intro U hU hU'
      have := hmin.2 U ⟨⟨x, mem_inter.mpr ⟨hxY, hU⟩⟩, y, mem_sdiff.mpr ⟨hyY, hU'⟩⟩
      unfold cutZ at this
      exact_mod_cast this
    obtain ⟨p, hp⟩ := optimal_of_critical G ih X hX hXc hxX hyX hcrit hev
    exact ⟨p, hp.toY Y⟩
  · obtain ⟨R, hR, hRX, hside⟩ := exists_spliced G ih X hX hXc
    exact ⟨R, odd_splice_YOptimal G Y X hmin hodd hind hR
      (hRX.trans (Nat.odd_iff.mp hodd)) hside⟩

theorem exists_YMinimal (G : Graph V E) (Y : Finset V) (h : ∃ S, Divides Y S) :
    ∃ X, YMinimal G Y X := by
  classical
  obtain ⟨S, hS⟩ := h
  obtain ⟨X, hX, hle⟩ := exists_min_image (univ.filter fun U => Divides Y U) (cutZ G)
    ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
  exact ⟨X, (mem_filter.mp hX).2, fun U hU => hle U (mem_filter.mpr ⟨mem_univ _, hU⟩)⟩

/-- The inner induction, on the size of `Y` (Lemma 14). -/
theorem exists_YOptimal (G : Graph V E)
    (ih : SmallerOptimal.{u, v} (Fintype.card V + Fintype.card E)) :
    ∀ (n : ℕ) (Y : Finset V), Y.card = n → ∃ p, IsYOptimalPairing G Y p := by
  intro n
  induction n with
  | zero =>
    intro Y hY
    obtain ⟨p, hp⟩ := exists_oddPairing G
    rw [card_eq_zero] at hY
    subst hY
    exact ⟨p, hp, fun S x _ hx => absurd hx (notMem_empty x)⟩
  | succ n ihY =>
    intro Y hY
    by_cases hind : ∀ e, G.left e ∉ Y → G.right e ∉ Y → G.left e = G.right e
    · by_cases hdiv : ∃ S, Divides Y S
      · obtain ⟨X, hX⟩ := exists_YMinimal G Y hdiv
        -- if `{ω}` is `Y`-minimal, remove `ω` from `Y`
        have vertical (ω : V) (hω : YMinimal G Y {ω}) : ∃ p, IsYOptimalPairing G Y p := by
          have hωY : ω ∈ Y := by
            obtain ⟨x, hx⟩ := hω.1.1
            simp only [mem_inter, mem_singleton] at hx
            exact hx.2 ▸ hx.1
          obtain ⟨p, hp⟩ := ihY (Y.erase ω) (by rw [card_erase_of_mem hωY, hY]; rfl)
          exact ⟨p, YOptimal_of_singleton G Y ω hω hind hp⟩
        by_cases h1 : 2 ≤ X.card
        · by_cases h2 : 2 ≤ Xᶜ.card
          · exact YOptimal_of_nonvertical G ih Y X hind hX h1 h2
          · have hpos : 0 < Xᶜ.card := by
              obtain ⟨y, hy⟩ := hX.1.2
              exact card_pos.mpr ⟨y, mem_compl.mpr (mem_sdiff.mp hy).2⟩
            obtain ⟨ω, hω⟩ := card_eq_one.mp (show Xᶜ.card = 1 by omega)
            exact vertical ω (hω ▸ hX.compl)
        · have hpos : 0 < X.card := by
            obtain ⟨x, hx⟩ := hX.1.1
            exact card_pos.mpr ⟨x, (mem_inter.mp hx).2⟩
          obtain ⟨ω, hω⟩ := card_eq_one.mp (show X.card = 1 by omega)
          exact vertical ω (hω ▸ hX)
      · obtain ⟨p, hp⟩ := exists_oddPairing G
        exact ⟨p, hp, fun S x hx hxY y hy hyY => absurd
          ⟨S, ⟨x, mem_inter.mpr ⟨hxY, hx⟩⟩, y, mem_sdiff.mpr ⟨hyY, hy⟩⟩ hdiv⟩
    · push Not at hind
      obtain ⟨e, hl, hr, hne⟩ := hind
      exact YOptimal_of_outside_edge G ih Y e hl hr hne

/-- The outer induction, on `card V + card E`. -/
theorem smallerOptimal (n : ℕ) : SmallerOptimal.{u, v} n := by
  induction n with
  | zero => intro W F _ _ _ H h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro W F _ _ _ H h
    have ih' : SmallerOptimal.{u, v} (Fintype.card W + Fintype.card F) :=
      fun W' F' _ _ _ H' h' => ih W' F' H' (by omega)
    obtain ⟨p, hp⟩ := exists_YOptimal H ih' _ univ rfl
    exact ⟨p, hp.1, fun S x hx y hy => hp.2 S x hx (mem_univ x) y hy (mem_univ y)⟩

end NashWilliams
