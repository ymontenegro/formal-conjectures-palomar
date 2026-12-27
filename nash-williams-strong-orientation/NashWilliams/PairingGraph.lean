/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.Transport

/-!
# Pairings as graphs, and gluing

A pairing is an involution, and also a graph with one edge for each pair. Pairings of the two
contracted graphs of a cut are glued to a pairing of the whole graph.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

@[expose] public section

namespace NashWilliams
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-! ### The graph of the pairs -/

/-- One edge for each orbit of size two. The fixed points give no edge. A numbering of `V` chooses
one end of each pair. -/
noncomputable def pairingGraph (p : V → V) :
    Graph V {v : V // Fintype.equivFin V v < Fintype.equivFin V (p v)} :=
  ⟨Subtype.val, fun v => p v.val⟩

/-- Each pair `{θ, p θ}` is an edge, in one of the two orders. -/
theorem pairingGraph_exists_edge (p : V → V) (hp : Function.Involutive p) {θ : V}
    (h : p θ ≠ θ) : ∃ e, ((pairingGraph p).left e = θ ∧ (pairingGraph p).right e = p θ) ∨
      ((pairingGraph p).left e = p θ ∧ (pairingGraph p).right e = θ) := by
  have hne : Fintype.equivFin V θ ≠ Fintype.equivFin V (p θ) :=
    fun he => h ((Fintype.equivFin V).injective he).symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨⟨θ, hlt⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨p θ, by rwa [hp θ]⟩, Or.inr ⟨rfl, hp θ⟩⟩

theorem pairingGraph_cut_card (p : V → V) (hp : Function.Involutive p) (S : Finset V) :
    (cut (pairingGraph p) S).card = pairCut p S := by
  unfold pairCut
  have hasymm (a b : {v : V // Fintype.equivFin V v < Fintype.equivFin V (p v)})
      (h : a.val = p b.val) : False := by
    have ha := a.property
    rw [h, hp b.val] at ha
    exact lt_asymm ha b.property
  apply card_bij (fun e _ => if e.val ∈ S then e.val else p e.val)
  · intro e he
    have he' : ¬ (e.val ∈ S ↔ p e.val ∈ S) := (mem_filter.mp he).2
    by_cases hs : e.val ∈ S <;> simp_all [hp e.val]
  · intro a _ b _ hab
    apply Subtype.ext
    by_cases hsa : a.val ∈ S <;> by_cases hsb : b.val ∈ S <;>
      simp only [hsa, hsb, ite_true, ite_false] at hab
    · exact hab
    · exact (hasymm a b hab).elim
    · exact (hasymm b a hab.symm).elim
    · exact hp.injective hab
  · intro v hv
    obtain ⟨hvS, hpvS⟩ := mem_filter.mp hv
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
      pairingGraph_exists_edge p hp (θ := v) (fun h => hpvS (h.symm ▸ hvS))
    · refine ⟨e, mem_filter.mpr ⟨mem_univ _, by rw [h1, h2]; simp [hvS, hpvS]⟩, ?_⟩
      change e.val = v at h1
      simp [h1, hvS]
    · refine ⟨e, mem_filter.mpr ⟨mem_univ _, by rw [h1, h2]; simp [hvS, hpvS]⟩, ?_⟩
      change e.val = p v at h1
      simp [h1, hpvS, hp v]

/-- In the graph of the pairs a vertex has degree zero if it is fixed and one otherwise. -/
theorem pairingGraph_degree (p : V → V) (hp : Function.Involutive p) (v : V) :
    degree (pairingGraph p) v = if p v = v then 0 else 1 := by
  have hc := degree_sum_cut (pairingGraph p) {v}
  have h0 : (univ.filter fun e => (pairingGraph p).left e ∈ ({v} : Finset V) ∧
      (pairingGraph p).right e ∈ ({v} : Finset V)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨h1, h2⟩ := (mem_filter.mp he).2
    rw [mem_singleton] at h1 h2
    have h3 := e.property
    change e.val = v at h1
    change p e.val = v at h2
    rw [h2, h1] at h3
    exact lt_irrefl _ h3
  rw [sum_singleton, h0, card_empty, mul_zero, zero_add, pairingGraph_cut_card p hp] at hc
  rw [hc, pairCut, filter_singleton]
  by_cases h : p v = v <;> simp [h]

/-! ### Gluing the pairings of the two contracted graphs -/

/-- The glued pairing, for two complementary sides `X` and `W`. -/
def glueAux (X W : Finset V) (p : Option X → Option X) (q : Option W → Option W) (v : V) : V :=
  if h : v ∈ X then
    match p (some ⟨v, h⟩) with
    | some x => x.val
    | none => (q none).elim v Subtype.val
  else if h : v ∈ W then
    match q (some ⟨v, h⟩) with
    | some y => y.val
    | none => (p none).elim v Subtype.val
  else v

section glueAux
variable {X W : Finset V} {p : Option X → Option X} {q : Option W → Option W}

theorem glueAux_comm (hW : ∀ v, v ∈ W ↔ v ∉ X) :
    glueAux X W p q = glueAux W X q p := by
  funext v
  by_cases h : v ∈ X
  · have h' : v ∉ W := fun h' => (hW v).mp h' h
    simp only [glueAux, h, h', dite_true, dite_false]
  · have h' : v ∈ W := (hW v).mpr h
    simp only [glueAux, h, h', dite_true, dite_false]

theorem glueAux_some {x x' : X} (h : p (some x) = some x') :
    glueAux X W p q x.val = x'.val := by
  simp only [glueAux, x.property, dite_true, Subtype.coe_eta, h]

theorem glueAux_none {x : X} {y : W} (h : p (some x) = none) (hq : q none = some y) :
    glueAux X W p q x.val = y.val := by
  simp only [glueAux, x.property, dite_true, Subtype.coe_eta, h, hq, Option.elim_some]

/-- The glued pairing on the side `X`. -/
theorem glueAux_cases (hp : Function.Involutive p) (hpq : p none = none ↔ q none = none)
    (x : X) : (∃ x', p (some x) = some x' ∧ glueAux X W p q x.val = x'.val) ∨
      ∃ y, p (some x) = none ∧ p none = some x ∧ q none = some y ∧
        glueAux X W p q x.val = y.val := by
  cases h : p (some x) with
  | some x' => exact Or.inl ⟨x', rfl, glueAux_some h⟩
  | none =>
    have hn : p none = some x := by rw [← h]; exact hp _
    cases hq : q none with
    | none => rw [hpq.mpr hq] at hn; cases hn
    | some y => exact Or.inr ⟨y, rfl, hn, rfl, glueAux_none h hq⟩

theorem glueAux_involutive_left (hW : ∀ v, v ∈ W ↔ v ∉ X) (hp : Function.Involutive p)
    (hq : Function.Involutive q) (hpq : p none = none ↔ q none = none) (x : X) :
    glueAux X W p q (glueAux X W p q x.val) = x.val := by
  rcases glueAux_cases hp hpq x with ⟨x', h, hg⟩ | ⟨y, h, hn, hy, hg⟩
  · rw [hg]
    exact glueAux_some (by rw [← h]; exact hp _)
  · rw [hg, glueAux_comm hW]
    exact glueAux_none (by rw [← hy]; exact hq _) hn

theorem glueAux_fixed_left (hW : ∀ v, v ∈ W ↔ v ∉ X) (hp : Function.Involutive p)
    (hpq : p none = none ↔ q none = none) (x : X) :
    glueAux X W p q x.val = x.val ↔ p (some x) = some x := by
  rcases glueAux_cases hp hpq x with ⟨x', h, hg⟩ | ⟨y, h, _, _, hg⟩
  · rw [hg, h, Option.some.injEq, Subtype.ext_iff]
  · rw [hg, h]
    refine iff_of_false (fun he => ?_) (by simp)
    exact (hW y.val).mp y.property (he ▸ x.property)

theorem glueAux_mem_iff (hW : ∀ v, v ∈ W ↔ v ∉ X) (hp : Function.Involutive p)
    (hpq : p none = none ↔ q none = none) {Z : Finset V} (hZ : Z ⊆ X) (x : X) :
    glueAux X W p q x.val ∈ Z ↔ p (some x) ∈ lift X Z := by
  rcases glueAux_cases hp hpq x with ⟨x', h, hg⟩ | ⟨y, h, _, _, hg⟩
  · rw [hg, h, some_mem_lift]
  · rw [hg, h]
    exact iff_of_false (fun he => (hW y.val).mp y.property (hZ he)) none_notMem_lift

theorem pairCut_glueAux_left (hW : ∀ v, v ∈ W ↔ v ∉ X) (hp : Function.Involutive p)
    (hpq : p none = none ↔ q none = none) {Z : Finset V} (hZ : Z ⊆ X) :
    pairCut (glueAux X W p q) Z = pairCut p (lift X Z) := by
  unfold pairCut
  apply card_bij (fun v _ => toOption X v)
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨(toOption_mem_lift hZ v).mpr h1, fun h => h2 ?_⟩
    rw [toOption_of_mem (hZ h1)] at h
    exact (glueAux_mem_iff hW hp hpq hZ ⟨v, hZ h1⟩).mpr h
  · intro a ha b _ hab
    by_contra hne
    exact toOption_ne (hZ (mem_filter.mp ha).1) hne hab
  · intro o ho
    obtain ⟨h1, h2⟩ := mem_filter.mp ho
    cases o with
    | none => exact (none_notMem_lift h1).elim
    | some x =>
      exact ⟨x.val, mem_filter.mpr ⟨some_mem_lift.mp h1,
        fun h => h2 ((glueAux_mem_iff hW hp hpq hZ x).mp h)⟩, toOption_coe x⟩

theorem glueAux_side_feasible (G : Graph V E) (hW : ∀ v, v ∈ W ↔ v ∉ X)
    (hp : IsOptimalPairing (contract G X) p) (hpq : p none = none ↔ q none = none)
    {Z : Finset V} (hZ : Z ⊆ X) {x y : V} (hx : x ∈ Z) (hy : y ∉ Z) :
    2 * (localConnectivity G x y / 2) + pairCut (glueAux X W p q) Z ≤ (cut G Z).card := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hconn := localConnectivity_contract_le G X (toOption_ne (hZ hx) hxy)
  have h := hp.2 (lift X Z) _ ((toOption_mem_lift hZ x).mpr hx) _
    (fun h => hy ((toOption_mem_lift hZ y).mp h))
  rw [cut_contract G hZ] at h
  rw [pairCut_glueAux_left hW hp.1.1 hpq hZ]
  omega

end glueAux

/-- The pairing glued from pairings of `contract G X` and `contract G Xᶜ`. If the contracted
vertices are fixed, all the pairs are kept. If not, the partners of the two contracted vertices are
paired. -/
def glue (X : Finset V) (p : Option X → Option X) (q : Option ↥Xᶜ → Option ↥Xᶜ) : V → V :=
  glueAux X Xᶜ p q

section glue
variable {G : Graph V E} {X : Finset V} {p : Option X → Option X} {q : Option ↥Xᶜ → Option ↥Xᶜ}

theorem IsOddPairing.none_fixed_iff (hp : IsOddPairing (contract G X) p) :
    p none = none ↔ Even (cut G X).card :=
  (hp.2 none).trans (even_degree_contract_none G X)

theorem IsOddPairing.none_fixed_iff_compl (hq : IsOddPairing (contract G Xᶜ) q) :
    q none = none ↔ Even (cut G X).card := by
  rw [hq.none_fixed_iff, cut_compl]

theorem isOddPairing_glue (hp : IsOddPairing (contract G X) p)
    (hq : IsOddPairing (contract G Xᶜ) q) : IsOddPairing G (glue X p q) := by
  have hW (v : V) : v ∈ Xᶜ ↔ v ∉ X := mem_compl
  have hX (v : V) : v ∈ X ↔ v ∉ Xᶜ := by simp
  have hpq := hp.none_fixed_iff.trans hq.none_fixed_iff_compl.symm
  unfold glue
  constructor
  · intro v
    by_cases hv : v ∈ X
    · exact glueAux_involutive_left hW hp.1 hq.1 hpq ⟨v, hv⟩
    · rw [glueAux_comm hW]
      exact glueAux_involutive_left hX hq.1 hp.1 hpq.symm ⟨v, mem_compl.mpr hv⟩
  · intro v
    by_cases hv : v ∈ X
    · rw [← degree_contract_some G X ⟨v, hv⟩, ← hp.2]
      exact glueAux_fixed_left hW hp.1 hpq ⟨v, hv⟩
    · rw [← degree_contract_some G Xᶜ ⟨v, mem_compl.mpr hv⟩, ← hq.2, glueAux_comm hW]
      exact glueAux_fixed_left hX hq.1 hpq.symm ⟨v, mem_compl.mpr hv⟩

theorem pairCut_glue_left (hp : IsOddPairing (contract G X) p)
    (hq : IsOddPairing (contract G Xᶜ) q) {Z : Finset V} (hZ : Z ⊆ X) :
    pairCut (glue X p q) Z = pairCut p (lift X Z) :=
  pairCut_glueAux_left (fun _ => mem_compl) hp.1
    (hp.none_fixed_iff.trans hq.none_fixed_iff_compl.symm) hZ

theorem pairCut_glue_right (hp : IsOddPairing (contract G X) p)
    (hq : IsOddPairing (contract G Xᶜ) q) {Z : Finset V} (hZ : Z ⊆ Xᶜ) :
    pairCut (glue X p q) Z = pairCut q (lift Xᶜ Z) := by
  rw [glue, glueAux_comm fun _ => mem_compl]
  exact pairCut_glueAux_left (fun _ => by simp) hq.1
    (hq.none_fixed_iff_compl.trans hp.none_fixed_iff.symm) hZ

/-- The cut of `X` separates one pair, the new one, if it is odd, and none if it is even. -/
theorem pairCut_glue_self (hp : IsOddPairing (contract G X) p)
    (hq : IsOddPairing (contract G Xᶜ) q) :
    pairCut (glue X p q) X = (cut G X).card % 2 := by
  have hlift : lift X X = ({none} : Finset (Option X))ᶜ := by
    ext o; cases o <;> simp
  rw [pairCut_glue_left hp hq Subset.rfl, hlift, pairCut_compl hp.1, pairCut, filter_singleton]
  by_cases h : p none = none
  · have he := Nat.even_iff.mp (hp.none_fixed_iff.mp h)
    simp [h, he]
  · have ho := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp fun he => h (hp.none_fixed_iff.mpr he))
    simp [h, ho]

/-- Lemma 13A: every set inside one of the two sides is feasible for the glued pairing. -/
theorem glue_side_feasible (hp : IsOptimalPairing (contract G X) p)
    (hq : IsOptimalPairing (contract G Xᶜ) q) (Z : Finset V) (hZ : Z ⊆ X ∨ Z ⊆ Xᶜ) :
    Feasible G (glue X p q) Z := by
  intro x hx y hy
  have hpq := hp.1.none_fixed_iff.trans hq.1.none_fixed_iff_compl.symm
  rcases hZ with hZ | hZ
  · exact glueAux_side_feasible G (fun _ => mem_compl) hp hpq hZ hx hy
  · rw [glue, glueAux_comm fun _ => mem_compl]
    exact glueAux_side_feasible G (fun _ => by simp) hq hpq.symm hZ hx hy

end glue
end NashWilliams
