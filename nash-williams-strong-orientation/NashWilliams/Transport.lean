/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.Basic

/-!
# Contracting one side of a cut

For `X : Finset V`, the contracted graph has vertices `Option X`, and `none` stands for the side
`Xᶜ`. The edges are the same. Those inside `Xᶜ` become loops at `none`, which are in no cut and
count twice in the degree.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

@[expose] public section

namespace NashWilliams
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The degree of a fiber of a map of vertices is the sum of the degrees. -/
theorem degree_mapVertices {W : Type*} [DecidableEq W] (G : Graph V E) (q : V → W) (w : W) :
    degree (G.mapVertices q) w = ∑ v with q v = w, degree G v := by
  unfold degree
  have h (f : E → V) : (univ.filter fun e => q (f e) = w).card =
      ∑ v with q v = w, (univ.filter fun e => f e = v).card := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter fun v => q v = w)
      (by intro e he; simpa using he)]
    apply sum_congr rfl
    intro v hv
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨hv, rfl⟩
  rw [sum_add_distrib]
  exact congrArg₂ (· + ·) (h G.left) (h G.right)

/-! ### The contraction -/

def toOption (X : Finset V) (v : V) : Option X := if h : v ∈ X then some ⟨v, h⟩ else none

theorem toOption_of_mem {X : Finset V} {v : V} (h : v ∈ X) : toOption X v = some ⟨v, h⟩ :=
  dif_pos h

theorem toOption_of_notMem {X : Finset V} {v : V} (h : v ∉ X) : toOption X v = none :=
  dif_neg h

theorem toOption_coe {X : Finset V} (x : X) : toOption X x.val = some x :=
  toOption_of_mem x.property

theorem toOption_eq_none {X : Finset V} {v : V} : toOption X v = none ↔ v ∉ X := by
  unfold toOption; split <;> simp_all

theorem toOption_eq_some {X : Finset V} {v : V} {x : X} : toOption X v = some x ↔ v = x.val := by
  constructor
  · intro h
    by_cases hv : v ∈ X
    · rw [toOption_of_mem hv] at h
      exact congrArg Subtype.val (Option.some.inj h)
    · rw [toOption_of_notMem hv] at h; cases h
  · rintro rfl; exact toOption_coe x

/-- The graph obtained by contracting `Xᶜ` to the vertex `none`. -/
def contract (G : Graph V E) (X : Finset V) : Graph (Option X) E := G.mapVertices (toOption X)

/-- The copy of `Z` in the contracted graph. Only the part of `Z` inside `X` is kept. -/
def lift (X Z : Finset V) : Finset (Option X) :=
  univ.filter fun o => ∃ x : X, o = some x ∧ x.val ∈ Z

@[simp] theorem some_mem_lift {X Z : Finset V} {x : X} : some x ∈ lift X Z ↔ x.val ∈ Z := by
  simp [lift]

@[simp] theorem none_notMem_lift {X Z : Finset V} : (none : Option X) ∉ lift X Z := by
  simp [lift]

theorem toOption_mem_lift {X Z : Finset V} (hZ : Z ⊆ X) (v : V) :
    toOption X v ∈ lift X Z ↔ v ∈ Z := by
  by_cases hv : v ∈ X
  · rw [toOption_of_mem hv, some_mem_lift]
  · rw [toOption_of_notMem hv]
    exact iff_of_false none_notMem_lift fun h => hv (hZ h)

theorem cut_contract (G : Graph V E) {X Z : Finset V} (hZ : Z ⊆ X) :
    cut (contract G X) (lift X Z) = cut G Z := by
  unfold contract
  rw [cut_mapVertices]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, toOption_mem_lift hZ]

theorem degree_contract_some (G : Graph V E) (X : Finset V) (x : X) :
    degree (contract G X) (some x) = degree G x.val := by
  unfold contract
  rw [degree_mapVertices]
  have h : (univ.filter fun v => toOption X v = some x) = {x.val} := by
    ext v; simp [toOption_eq_some]
  rw [h, sum_singleton]

theorem degree_contract_none (G : Graph V E) (X : Finset V) :
    degree (contract G X) none = ∑ v ∈ Xᶜ, degree G v := by
  unfold contract
  rw [degree_mapVertices]
  apply sum_congr _ fun _ _ => rfl
  ext v; simp [toOption_eq_none]

/-- The degree of the contracted vertex has the parity of the cut. -/
theorem degree_contract_none_mod (G : Graph V E) (X : Finset V) :
    degree (contract G X) none % 2 = (cut G X).card % 2 := by
  rw [degree_contract_none, degree_sum_cut, cut_compl]
  omega

theorem even_degree_contract_none (G : Graph V E) (X : Finset V) :
    Even (degree (contract G X) none) ↔ Even (cut G X).card := by
  rw [Nat.even_iff, Nat.even_iff, degree_contract_none_mod]

/-- Contraction does not decrease the connectivity of two vertices that remain different. -/
theorem localConnectivity_contract_le (G : Graph V E) (X : Finset V) {x y : V}
    (h : toOption X x ≠ toOption X y) :
    localConnectivity G x y ≤
      localConnectivity (contract G X) (toOption X x) (toOption X y) :=
  localConnectivity_mapVertices G (toOption X) h

theorem toOption_ne {X : Finset V} {x y : V} (hx : x ∈ X) (hxy : x ≠ y) :
    toOption X x ≠ toOption X y := by
  rw [toOption_of_mem hx]
  exact fun h => hxy (toOption_eq_some.mp h.symm).symm

/-! ### The measure `card V + card E` decreases -/

theorem card_contract_lt {X : Finset V} (h : 2 ≤ Xᶜ.card) :
    Fintype.card (Option X) < Fintype.card V := by
  have := card_add_card_compl X
  rw [Fintype.card_option, Fintype.card_coe]
  omega

theorem card_contract_compl_lt {X : Finset V} (h : 2 ≤ X.card) :
    Fintype.card (Option ↥Xᶜ) < Fintype.card V :=
  card_contract_lt (by rwa [compl_compl])

theorem measure_contract_lt {X : Finset V} (h : 2 ≤ Xᶜ.card) :
    Fintype.card (Option X) + Fintype.card E < Fintype.card V + Fintype.card E :=
  Nat.add_lt_add_right (card_contract_lt h) _

theorem measure_contract_compl_lt {X : Finset V} (h : 2 ≤ X.card) :
    Fintype.card (Option ↥Xᶜ) + Fintype.card E < Fintype.card V + Fintype.card E :=
  Nat.add_lt_add_right (card_contract_compl_lt h) _

end NashWilliams
