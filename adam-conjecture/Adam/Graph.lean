/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Adam.Paths
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# A bipartite oriented graph on 70 vertices

Use indices modulo ten. Each of the six right vertices of type `i` has
predecessors `i` and `i + 1`, and successors `i + 5` and `i + 6`, on the left.
This is an independent-set blow-up of one side of Thomassen's $D_{20}$.
-/

@[expose] public section

namespace AdamConjecture.Example

abbrev I := Fin 10
abbrev J := Fin 6
abbrev Vertex := I ⊕ (I × J)
abbrev L (i : I) : Vertex := .inl i
abbrev R (i : I) (j : J) : Vertex := .inr (i, j)

def graph : Digraph Vertex where
  Adj
    | .inl x, .inr (i, _) => x = i ∨ x = i + 1
    | .inr (i, _), .inl x => x = i + 5 ∨ x = i + 6
    | _, _ => False

@[simp] theorem adj_LR (x i : I) (j : J) :
    graph.Adj (L x) (R i j) ↔ x = i ∨ x = i + 1 := Iff.rfl

@[simp] theorem adj_RL (i : I) (j : J) (x : I) :
    graph.Adj (R i j) (L x) ↔ x = i + 5 ∨ x = i + 6 := Iff.rfl

theorem oriented : IsOriented graph := by
  have h : ∀ i x : I, (x = i ∨ x = i + 1) → ¬ (x = i + 5 ∨ x = i + 6) := by decide
  constructor
  · rintro (x | ⟨i, j⟩) <;> exact id
  · rintro (x | ⟨i, j⟩) (y | ⟨k, l⟩) ha hb
    · exact ha
    · exact h k x ha hb
    · exact h i y hb ha
    · exact ha

/-- The allowed left vertices and the available twins of each type. -/
def pool (A : Finset I) (B : I → Finset J) : Set Vertex :=
  {v | match v with
    | .inl x => x ∈ A
    | .inr (i, j) => j ∈ B i}

@[simp] theorem pool_L {A : Finset I} {B : I → Finset J} {x : I} :
    L x ∈ pool A B ↔ x ∈ A := Iff.rfl

@[simp] theorem pool_R {A : Finset I} {B : I → Finset J} {i : I} {j : J} :
    R i j ∈ pool A B ↔ j ∈ B i := Iff.rfl

theorem pool_erase_L (A : Finset I) (B : I → Finset J) (x : I) :
    pool A B \ {L x} = pool (A.erase x) B := by
  ext v
  rcases v with i | ⟨i, j⟩
  · change (i ∈ A ∧ _ ) ↔ i ∈ A.erase x
    simp [L, and_comm]
  · simp [pool, L]

def pop (B : I → Finset J) (i : I) (j : J) (k : I) : Finset J :=
  if k = i then (B k).erase j else B k

theorem pool_erase_R (A : Finset I) (B : I → Finset J) (i : I) (j : J) :
    pool A B \ {R i j} = pool A (pop B i j) := by
  ext v
  rcases v with x | ⟨k, l⟩
  · simp [pool, R]
  · change (l ∈ B k ∧ _) ↔ l ∈ pop B i j k
    by_cases hk : k = i <;> simp [pop, R, hk, and_comm]

/-- A compact recursion with fuel for the remaining left vertices.
Each step removes a left vertex and, unless it ends the path, uses one twin. -/
def walkCount : ℕ → (I → Bool) → (I → ℕ) → I → I → ℕ
  | 0, _, _, _, _ => 0
  | n + 1, a, b, x, y =>
    if a x then
      if x = y then 1
      else
        let a' := fun k => k != x && a k
        let branch := fun i =>
          let b' := fun k => if k = i then b k - 1 else b k
          b i * (walkCount n a' b' (i + 5) y + walkCount n a' b' (i + 6) y)
        branch x + branch (x - 1)
    else 0

def count (x y : I) : ℕ :=
  walkCount 10 (fun _ => true) (fun k => if k = 0 then 5 else 6) x y

end AdamConjecture.Example
