/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Adam.Reduction

/-!
# Transport the representative reversal to every arc

Conjugating a cyclic permutation relabels the vertices. Taking its inverse
reverses the direction of the cycle. These two operations let us use both
automorphisms and isomorphisms to the graph with all arcs reversed.
-/

@[expose] public section

namespace AdamConjecture

open Equiv

variable {V : Type*} {G H : Digraph V}

theorem relabel_cycle (p : Perm V) (h : ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y))
    {σ : Perm V} (hs : σ ∈ cycles G) : p * σ * p⁻¹ ∈ cycles H := by
  refine ⟨hs.1.conj, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := p.surjective z
  have hp : p⁻¹ (p x) = x := by simp
  simp only [Perm.mul_apply, hp, ne_eq, p.injective.eq_iff]
  exact fun hn => (h _ _).mp (hs.2 _ hn)

theorem relabel_count (p : Perm V) (h : ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y)) :
    numDirectedCycles G = numDirectedCycles H := by
  change (cycles G).ncard = (cycles H).ncard
  refine Set.ncard_congr (fun σ _ => p * σ * p⁻¹)
    (fun _ hs => relabel_cycle p h hs) ?_ ?_
  · exact fun _ _ _ _ he => mul_left_cancel (mul_right_cancel he)
  · intro σ hs
    have hp : ∀ x y, H.Adj x y ↔ G.Adj (p⁻¹ x) (p⁻¹ y) := by
      intro x y
      simpa using (h (p⁻¹ x) (p⁻¹ y)).symm
    refine ⟨_, relabel_cycle p⁻¹ hp hs, ?_⟩
    simp [mul_assoc]

theorem invert_cycle (h : ∀ x y, G.Adj x y ↔ H.Adj y x)
    {σ : Perm V} (hs : σ ∈ cycles G) : σ⁻¹ ∈ cycles H := by
  refine ⟨hs.1.inv, ?_⟩
  intro x hx
  have hn : σ (σ⁻¹ x) ≠ σ⁻¹ x := by simpa using hx.symm
  simpa using (h _ _).mp (hs.2 _ hn)

theorem invert_count (h : ∀ x y, G.Adj x y ↔ H.Adj y x) :
    numDirectedCycles G = numDirectedCycles H := by
  change (cycles G).ncard = (cycles H).ncard
  refine Set.ncard_congr (fun σ _ => σ⁻¹)
    (fun _ hs => invert_cycle h hs) (fun _ _ _ _ he => inv_injective he) ?_
  intro σ hs
  exact ⟨_, invert_cycle (G := H) (H := G) (fun x y => (h y x).symm) hs, inv_inv σ⟩

theorem relabel_reverse (p : Perm V) (h : ∀ x y, G.Adj x y ↔ G.Adj (p x) (p y))
    (u v : V) :
    numDirectedCycles (reverseArc G u v) = numDirectedCycles (reverseArc G (p u) (p v)) := by
  apply relabel_count p
  intro x y
  simp only [reverseArc, p.injective.eq_iff, ← h]

theorem invert_reverse (p : Perm V) (h : ∀ x y, G.Adj x y ↔ G.Adj (p y) (p x))
    (u v : V) :
    numDirectedCycles (reverseArc G u v) = numDirectedCycles (reverseArc G (p v) (p u)) := by
  let K : Digraph V := ⟨fun x y => (reverseArc G u v).Adj y x⟩
  refine (invert_count (G := reverseArc G u v) (H := K) (fun _ _ => Iff.rfl)).trans ?_
  apply relabel_count p
  intro x y
  simp only [K, reverseArc, p.injective.eq_iff, ← h, and_comm]

namespace Example

def rotate (k : I) (l : J) : Perm Vertex :=
  sumCongr (Equiv.addRight k) (prodCongr (Equiv.addRight k) (swap 0 l))

def reflect : Perm Vertex :=
  sumCongr (Equiv.subLeft 1) (prodCongr (Equiv.subLeft 0) (Equiv.refl _))

def turn : Perm Vertex :=
  sumCongr (Equiv.addRight 5) (Equiv.refl _)

theorem rotate_adj (k : I) (l : J) (u v : Vertex) :
    graph.Adj u v ↔ graph.Adj (rotate k l u) (rotate k l v) := by
  rcases u with x | ⟨i, j⟩ <;> rcases v with y | ⟨b, c⟩
  · rfl
  · change (x = b ∨ x = b + 1) ↔ x + k = b + k ∨ x + k = b + k + 1
    rw [add_right_comm b k 1]
    simp
  · change (y = i + 5 ∨ y = i + 6) ↔ y + k = i + k + 5 ∨ y + k = i + k + 6
    rw [add_right_comm i k 5, add_right_comm i k 6]
    simp
  · rfl

theorem reflect_adj (u v : Vertex) : graph.Adj u v ↔ graph.Adj (reflect u) (reflect v) := by
  have h₁ : ∀ x i : I, (x = i ∨ x = i + 1) ↔
      1 - x = 0 - i ∨ 1 - x = 0 - i + 1 := by decide +kernel
  have h₂ : ∀ x i : I, (x = i + 5 ∨ x = i + 6) ↔
      1 - x = 0 - i + 5 ∨ 1 - x = 0 - i + 6 := by decide +kernel
  rcases u with x | ⟨i, j⟩ <;> rcases v with y | ⟨b, c⟩
  · rfl
  · exact h₁ x b
  · exact h₂ y i
  · rfl

theorem turn_adj (u v : Vertex) : graph.Adj u v ↔ graph.Adj (turn v) (turn u) := by
  have h₁ : ∀ x i : I, (x = i ∨ x = i + 1) ↔ x + 5 = i + 5 ∨ x + 5 = i + 6 :=
    by decide +kernel
  have h₂ : ∀ x i : I, (x = i + 5 ∨ x = i + 6) ↔ x + 5 = i ∨ x + 5 = i + 1 :=
    by decide +kernel
  rcases u with x | ⟨i, j⟩ <;> rcases v with y | ⟨b, c⟩
  · rfl
  · exact h₁ x b
  · exact h₂ y i
  · rfl

theorem outgoing (i : I) (j : J) (x : I) (hx : x = i ∨ x = i + 1) :
    numDirectedCycles graph < numDirectedCycles (reverseArc graph (L x) (R i j)) := by
  have base (z : I) (hz : z = 0 ∨ z = 1) :
      numDirectedCycles graph < numDirectedCycles (reverseArc graph (L z) (R 0 0)) := by
    rcases hz with rfl | rfl
    · exact representative
    · exact lt_of_lt_of_eq representative (relabel_reverse reflect reflect_adj (L 0) (R 0 0))
  have go (z : I) (hz : z = 0 ∨ z = 1) :
      numDirectedCycles graph < numDirectedCycles (reverseArc graph (L (z + i)) (R i j)) := by
    have h := lt_of_lt_of_eq (base z hz)
      (relabel_reverse (rotate i j) (rotate_adj i j) (L z) (R 0 0))
    simpa [rotate, R, L] using h
  rcases hx with rfl | rfl
  · simpa using go 0 (Or.inl rfl)
  · simpa [add_comm] using go 1 (Or.inr rfl)

theorem all_reverse (u v : Vertex) (ha : graph.Adj u v) :
    numDirectedCycles graph < numDirectedCycles (reverseArc graph u v) := by
  rcases u with x | ⟨i, j⟩ <;> rcases v with y | ⟨b, c⟩
  · exact False.elim ha
  · exact outgoing b c x ha
  · have h : graph.Adj (L (y + 5)) (R i j) := (turn_adj _ _).mp ha
    have h' := lt_of_lt_of_eq (outgoing i j (y + 5) h)
      (invert_reverse turn turn_adj (L (y + 5)) (R i j))
    have he : ∀ k : I, k + 5 + 5 = k := by decide
    change numDirectedCycles graph <
      numDirectedCycles (reverseArc graph (R i j) (L (y + 5 + 5))) at h'
    rw [he] at h'
    exact h'
  · exact False.elim ha

end Example
end AdamConjecture
