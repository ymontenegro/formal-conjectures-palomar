module

import Statement

namespace TJoins.Examples
open Finset

/-- Dos terminales, n aristas paralelas y un lazo en cada extremo. -/
def bundle (n : ℕ) : Multi Bool (Option (Option (Fin n))) where
  a := fun e => match e with
    | none => true
    | _ => false
  b := fun e => match e with
    | some none => false
    | _ => true

example : (univ : Finset Bool).card % 2 = 0 := by decide
example : ∀ v, deg (bundle 4) univ v % 2 = 0 := by decide
example : Minimum (bundle 4) univ 4 := by
  unfold Minimum Lower
  decide
example : Packed (bundle 4) univ (4 / 2) := by
  refine ⟨fun i : Fin 2 => if i.val = 0 then {some (some 0)} else {some (some 1)}, ?_, ?_⟩
  · unfold isJoin
    decide
  · unfold Pairwise
    decide

example : isJoin (bundle 3) univ univ := by unfold isJoin; decide
example : Minimum (bundle 3) univ 3 := by unfold Minimum Lower; decide
example : Minimum (bundle 1) univ 1 := by unfold Minimum Lower; decide
example : Minimum (bundle 0) univ 0 := by unfold Minimum Lower; decide
example (n : ℕ) : Lower (bundle 0) ∅ n := by simp [Lower]
example (n : ℕ) : ¬ Minimum (bundle 0) ∅ n := by simp [Minimum]

example : deg (bundle 4) univ false = 6 := by decide

/-- Camino de longitud dos con cada arista duplicada. El centro no es terminal. -/
def doubledPath : Multi (Fin 3) (Fin 4) where
  a e := if e.val < 2 then 0 else 2
  b _ := 1

example : ∀ v, deg doubledPath univ v % 2 = 0 := by decide
example : Minimum doubledPath {0,2} 2 := by unfold Minimum Lower; decide
example : isJoin doubledPath {0,2} {0,2} := by unfold isJoin; decide

example (k : ℕ) : Packed (bundle 0) ∅ k := by
  refine ⟨fun _ => ∅, ?_, ?_⟩
  · simp [isJoin,deg,bit]
  · intro i j _
    simp

end TJoins.Examples
