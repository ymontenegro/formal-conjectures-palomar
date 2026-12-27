/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Push

/-!
# Definitions and basic lemmas

The definitions up to `IsOptimalPairing` are those of `Challenge.lean`. The other definitions are
used in the proofs.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace NashWilliams
open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A multigraph with vertices `V` and edges `E`. The edge `e` joins `left e` and `right e`. The
order of the two ends has no meaning by itself; it is used to describe orientations. -/
structure Graph (V E : Type*) where
  left : E → V
  right : E → V

/-- The edges with exactly one end in `S`. A loop is in no cut. -/
def cut (G : Graph V E) (S : Finset V) : Finset E :=
  univ.filter fun e => ¬ (G.left e ∈ S ↔ G.right e ∈ S)

/-- The edges that leave `S` in the orientation `o`, which directs `e` from `left e` to `right e` if
`o e = true`, and from `right e` to `left e` if `o e = false`. -/
def outCut (G : Graph V E) (o : E → Bool) (S : Finset V) : Finset E :=
  univ.filter fun e => if o e then G.left e ∈ S ∧ G.right e ∉ S
    else G.right e ∈ S ∧ G.left e ∉ S

/-- The edge connectivity between `x` and `y`: the minimum size of a cut that separates them. The
minimum is over a nonempty family if `x ≠ y`, since `{x}` separates them. For `x = y` the value is
`0` by convention. -/
noncomputable def localConnectivity (G : Graph V E) (x y : V) : ℕ :=
  if x = y then 0 else sInf {n | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ (cut G S).card = n}

/-- The arc connectivity from `x` to `y` in the orientation `o`: the minimum number of edges that
leave a set that contains `x` and not `y`. For `x = y` the value is `0` by convention. -/
noncomputable def directedConnectivity (G : Graph V E) (o : E → Bool) (x y : V) : ℕ :=
  if x = y then 0 else sInf {n | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ (outCut G o S).card = n}

/-- The orientation `o` keeps at least half of every local connectivity, rounded down. The division
is that of natural numbers. Nash-Williams calls these orientations admissible. -/
def WellBalanced (G : Graph V E) (o : E → Bool) : Prop :=
  ∀ x y, localConnectivity G x y / 2 ≤ directedConnectivity G o x y

/-! ### Pairings and local demands -/

/-- The degree of `v`. A loop counts twice. -/
def degree (G : Graph V E) (v : V) : ℕ :=
  (univ.filter fun e => G.left e = v).card + (univ.filter fun e => G.right e = v).card

/-- For an involution `p`, the number of pairs `{v, p v}` separated by `S`. -/
def pairCut (p : V → V) (S : Finset V) : ℕ := (S.filter fun v => p v ∉ S).card

/-- An odd-vertex-pairing: an involution `p` whose fixed points are the vertices of even degree. It
pairs each vertex `v` of odd degree with `p v`. -/
def IsOddPairing (G : Graph V E) (p : V → V) : Prop :=
  Function.Involutive p ∧ ∀ v, p v = v ↔ Even (degree G v)

/-- The cut of `S` has room for the pairs separated by `S` and for the local connectivity, rounded
down to an even number, of any two vertices separated by `S`. -/
def Feasible (G : Graph V E) (p : V → V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, 2 * (localConnectivity G x y / 2) + pairCut p S ≤ (cut G S).card

/-- An optimal odd-vertex-pairing, in the form of Corollary 3D of Nash-Williams: every set of
vertices is `Feasible`. -/
def IsOptimalPairing (G : Graph V E) (p : V → V) : Prop :=
  IsOddPairing G p ∧ ∀ S, Feasible G p S

/-- Optimality only for pairs of vertices of `Y`, in the form of Corollary 3C. -/
def IsYOptimalPairing (G : Graph V E) (Y : Finset V) (p : V → V) : Prop :=
  IsOddPairing G p ∧ ∀ S : Finset V, ∀ x ∈ S, x ∈ Y → ∀ y ∉ S, y ∈ Y →
    2 * (localConnectivity G x y / 2) + pairCut p S ≤ (cut G S).card

def cutZ (G : Graph V E) (S : Finset V) : ℤ := (cut G S).card

/-- The reduced degree of `S` with respect to the pairing. -/
def pairReducedCut (G : Graph V E) (p : V → V) (S : Finset V) : ℤ := cutZ G S - pairCut p S

def Divides (Y S : Finset V) : Prop := (Y ∩ S).Nonempty ∧ (Y \ S).Nonempty

def YMinimal (G : Graph V E) (Y T : Finset V) : Prop :=
  Divides Y T ∧ ∀ U : Finset V, Divides Y U → cutZ G T ≤ cutZ G U

/-- No edge, except loops, has both ends outside `Y`. -/
def OutsideIndependent (G : Graph V E) (Y : Finset V) : Prop :=
  ∀ e, G.left e ∉ Y → G.right e ∉ Y → G.left e = G.right e

def Graph.mapVertices {W : Type*} (G : Graph V E) (q : V → W) : Graph W E :=
  ⟨q ∘ G.left, q ∘ G.right⟩

def Graph.deleteEdge (G : Graph V E) (e : E) : Graph V {f : E // f ≠ e} :=
  ⟨fun f => G.left f.val, fun f => G.right f.val⟩

/-! ### Basic lemmas -/

theorem localConnectivity_le_cut (G : Graph V E) (S : Finset V) {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) : localConnectivity G x y ≤ (cut G S).card := by
  have hxy : x ≠ y := by rintro rfl; exact hy hx
  simp only [localConnectivity, if_neg hxy]
  exact csInf_le' ⟨S, hx, hy, rfl⟩

theorem localConnectivity_self (G : Graph V E) (x : V) : localConnectivity G x x = 0 := by
  simp [localConnectivity]

theorem localConnectivity_attained (G : Graph V E) {x y : V} (hxy : x ≠ y) :
    ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ (cut G S).card = localConnectivity G x y := by
  have hn : {n | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ (cut G S).card = n}.Nonempty :=
    ⟨(cut G {x}).card, {x}, by simp, by simpa using hxy.symm, rfl⟩
  have hm := csInf_mem hn
  simpa only [localConnectivity, if_neg hxy, Set.mem_setOf_eq] using hm

theorem le_localConnectivity (G : Graph V E) {x y : V} (hxy : x ≠ y) {k : ℕ}
    (h : ∀ S : Finset V, x ∈ S → y ∉ S → k ≤ (cut G S).card) :
    k ≤ localConnectivity G x y := by
  obtain ⟨S, hx, hy, hS⟩ := localConnectivity_attained G hxy
  exact hS ▸ h S hx hy

theorem cut_compl (G : Graph V E) (S : Finset V) : cut G Sᶜ = cut G S := by
  ext e
  simp only [cut, mem_filter, mem_univ, true_and, mem_compl]
  tauto

theorem localConnectivity_symm (G : Graph V E) (x y : V) :
    localConnectivity G x y = localConnectivity G y x := by
  by_cases hxy : x = y
  · subst y; rfl
  have aux (a b : V) (hab : a ≠ b) : localConnectivity G a b ≤ localConnectivity G b a :=
    le_localConnectivity G hab.symm fun S hb ha => by
      rw [← cut_compl G S]
      exact localConnectivity_le_cut G _ (by simpa) (by simpa)
  exact le_antisymm (aux x y hxy) (aux y x (Ne.symm hxy))

theorem cut_card_eq_sum (G : Graph V E) (S : Finset V) :
    (cut G S).card = ∑ e : E, if ¬ (G.left e ∈ S ↔ G.right e ∈ S) then 1 else 0 :=
  (Finset.sum_boole (fun e => ¬ (G.left e ∈ S ↔ G.right e ∈ S)) univ).symm

theorem pairCut_compl {p : V → V} (hp : Function.Involutive p) (S : Finset V) :
    pairCut p Sᶜ = pairCut p S := by
  unfold pairCut
  apply card_bij (fun v _ => p v)
  · intro v hv
    simp only [mem_filter, mem_compl, not_not] at hv ⊢
    exact ⟨hv.2, by simpa [hp v] using hv.1⟩
  · intro a _ b _ hab
    exact hp.injective hab
  · intro v hv
    obtain ⟨hvS, hpvS⟩ := mem_filter.mp hv
    exact ⟨p v, by simp [hpvS, hvS, hp v], hp v⟩

theorem Feasible.compl {G : Graph V E} {p : V → V} (hp : Function.Involutive p)
    {S : Finset V} (h : Feasible G p S) : Feasible G p Sᶜ := by
  intro x hx y hy
  rw [cut_compl, pairCut_compl hp, localConnectivity_symm]
  exact h y (by simpa using hy) x (by simpa using hx)

theorem Divides.compl {Y S : Finset V} (h : Divides Y S) : Divides Y Sᶜ := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  simp only [mem_inter, mem_sdiff] at hx hy
  exact ⟨⟨y, by simp [hy]⟩, x, by simp [hx]⟩

theorem cutZ_compl (G : Graph V E) (S : Finset V) : cutZ G Sᶜ = cutZ G S := by
  simp only [cutZ, cut_compl]

theorem YMinimal.compl {G : Graph V E} {Y X : Finset V} (h : YMinimal G Y X) :
    YMinimal G Y Xᶜ := ⟨h.1.compl, by rw [cutZ_compl]; exact h.2⟩

theorem cut_mapVertices {W : Type*} [DecidableEq W]
    (G : Graph V E) (q : V → W) (S : Finset W) :
    cut (G.mapVertices q) S = cut G (univ.filter fun v => q v ∈ S) := by
  unfold cut
  apply Finset.filter_congr
  intro e _
  simp only [Graph.mapVertices, Function.comp_apply, mem_filter, mem_univ, true_and]

theorem localConnectivity_mapVertices {W : Type*} [Fintype W] [DecidableEq W]
    (G : Graph V E) (q : V → W) {x y : V} (hxy : q x ≠ q y) :
    localConnectivity G x y ≤ localConnectivity (G.mapVertices q) (q x) (q y) :=
  le_localConnectivity _ hxy fun S hx hy => by
    rw [cut_mapVertices]
    exact localConnectivity_le_cut G _ (by simpa) (by simpa)

theorem degree_eq_sum (G : Graph V E) (v : V) :
    degree G v = ∑ e : E, ((if G.left e = v then 1 else 0) +
      (if G.right e = v then 1 else 0)) := by
  unfold degree
  rw [sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_boole (fun e => G.left e = v) univ).symm
    (sum_boole (fun e => G.right e = v) univ).symm

theorem degree_sum_cut (G : Graph V E) (S : Finset V) :
    ∑ v ∈ S, degree G v =
      2 * (univ.filter fun e => G.left e ∈ S ∧ G.right e ∈ S).card + (cut G S).card := by
  have hi : (univ.filter fun e => G.left e ∈ S ∧ G.right e ∈ S).card =
      ∑ e : E, if G.left e ∈ S ∧ G.right e ∈ S then 1 else 0 := (sum_boole _ univ).symm
  simp only [degree_eq_sum]
  rw [sum_comm]
  simp only [sum_add_distrib]
  have hv (a : V) : ∑ v ∈ S, (if a = v then 1 else 0) = if a ∈ S then 1 else (0 : ℕ) := by
    simp [eq_comm]
  simp only [hv]
  rw [hi, cut_card_eq_sum, mul_sum]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hl : G.left e ∈ S <;> by_cases hr : G.right e ∈ S <;> simp [hl, hr]

/-- A set closed under an involution without fixed points in it has even cardinality. -/
theorem even_card_of_involution {p : V → V} (hp : Function.Involutive p) (S : Finset V)
    (hS : ∀ v ∈ S, p v ∈ S) (hne : ∀ v ∈ S, p v ≠ v) : Even S.card := by
  have h : ∑ v ∈ S, (1 : ZMod 2) = 0 :=
    sum_involution (fun v _ => p v) (fun _ _ => by decide) (fun v hv _ => hne v hv)
      (fun v hv => hS v hv) (fun v _ => hp v)
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).mp h

/-- A cut has the parity of the number of vertices of odd degree on one side (Lemma 3). -/
theorem cut_mod_two (G : Graph V E) (S : Finset V) :
    (cut G S).card % 2 = (S.filter fun v => ¬ Even (degree G v)).card % 2 := by
  have h := degree_sum_cut G S
  have h2 : (∑ v ∈ S, degree G v) % 2 = (S.filter fun v => ¬ Even (degree G v)).card % 2 := by
    rw [sum_nat_mod, card_filter]
    congr 1
    apply sum_congr rfl
    intro v _
    by_cases hv : Even (degree G v)
    · simp [hv, Nat.even_iff.mp hv]
    · simp [hv, Nat.not_even_iff.mp hv]
  omega

/-- The size of a cut and the number of pairs it separates have the same parity (Corollary 3A). -/
theorem IsOddPairing.pairCut_mod_two {G : Graph V E} {p : V → V} (h : IsOddPairing G p)
    (S : Finset V) : pairCut p S % 2 = (cut G S).card % 2 := by
  rw [cut_mod_two]
  have hs : S.filter (fun v => ¬ Even (degree G v)) = S.filter fun v => p v ≠ v := by
    apply filter_congr; intro v _; rw [← h.2 v]
  have hsplit := card_filter_add_card_filter_not (s := S.filter fun v => p v ≠ v)
    (fun v => p v ∉ S)
  have h1 : (S.filter fun v => p v ≠ v).filter (fun v => p v ∉ S) =
      S.filter fun v => p v ∉ S := by
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, fun hh => b (hh.symm ▸ a)⟩, b⟩
  have h2 : Even ((S.filter fun v => p v ≠ v).filter (fun v => ¬ p v ∉ S)).card := by
    apply even_card_of_involution h.1
    · intro v hv
      simp only [mem_filter, not_not] at hv ⊢
      refine ⟨⟨hv.2, ?_⟩, by rw [h.1 v]; exact hv.1.1⟩
      rw [h.1 v]; exact hv.1.2.symm
    · intro v hv
      exact (mem_filter.mp (mem_filter.mp hv).1).2
  rw [hs]
  rw [h1] at hsplit
  unfold pairCut
  obtain ⟨k, hk⟩ := h2
  omega

theorem IsOddPairing.pairReducedCut_even {G : Graph V E} {p : V → V} (h : IsOddPairing G p)
    (S : Finset V) : Even (pairReducedCut G p S) := by
  have := h.pairCut_mod_two S
  rw [Int.even_iff]
  unfold pairReducedCut cutZ
  omega

end NashWilliams
