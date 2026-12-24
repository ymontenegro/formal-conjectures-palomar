/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import PeakNesting.Paths

/-! # `IsPath` and `height` in terms of the running height of a word `w : ℕ → Step` -/

@[expose] public section

namespace PnestULC
open Step

/-- Height after one step. -/
def next : ℕ → Step → ℕ
  | h, U => h + 1
  | h, D => h - 1
  | h, H => h
  | h, Hs => h

/-- Height after `i` steps of `w`, starting at `h`. -/
def run (w : ℕ → Step) (h : ℕ) : ℕ → ℕ
  | 0 => h
  | i + 1 => next (run w h i) (w i)

lemma run_shift (w : ℕ → Step) (h i : ℕ) :
    run (fun j => w (j + 1)) (next h (w 0)) i = run w h (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run, ih]; rfl

lemma isPath_cons (c : Bool) (h : ℕ) (s : Step) (l : List Step) :
    IsPath c h (s :: l) ↔
      ((s = D → h ≠ 0) ∧ (s = Hs → ¬ (c = true ∧ h = 0))) ∧ IsPath c (next h s) l := by
  cases s <;> cases h <;> simp [IsPath, next]

lemma height_cons (h : ℕ) (s : Step) (l : List Step) :
    height h (s :: l) = max h (height (next h s) l) := by
  cases s <;> rfl

lemma isPath_ofFn (c : Bool) (m : ℕ) : ∀ (w : ℕ → Step) (h : ℕ),
    IsPath c h (List.ofFn fun i : Fin m => w i) ↔
      run w h m = 0 ∧ ∀ i < m, (w i = D → run w h i ≠ 0) ∧
        (w i = Hs → ¬ (c = true ∧ run w h i = 0)) := by
  induction m with
  | zero => intro w h; simp [IsPath, run]
  | succ m ih =>
    intro w h
    have := ih (fun j => w (j + 1)) (next h (w 0))
    simp only [run_shift] at this
    rw [List.ofFn_succ, isPath_cons]
    simp only [Fin.val_succ, Fin.val_zero]
    rw [this]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h1, fun i hi => ?_⟩
      rcases i with _ | i
      · exact h0
      · exact h2 i (by omega)
    · rintro ⟨h1, h2⟩
      exact ⟨h2 0 (by omega), h1, fun i hi => h2 (i + 1) (by omega)⟩

lemma height_ofFn_le (m k : ℕ) : ∀ (w : ℕ → Step) (h : ℕ),
    height h (List.ofFn fun i : Fin m => w i) ≤ k ↔ ∀ i ≤ m, run w h i ≤ k := by
  induction m with
  | zero => intro w h; simp [height, run]
  | succ m ih =>
    intro w h
    have := ih (fun j => w (j + 1)) (next h (w 0))
    simp only [run_shift] at this
    rw [List.ofFn_succ, height_cons, max_le_iff]
    simp only [Fin.val_succ, Fin.val_zero]
    rw [this]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      rcases i with _ | i
      · exact h0
      · exact h1 i (by omega)
    · intro h1
      exact ⟨h1 0 (by omega), fun i hi => h1 (i + 1) (by omega)⟩

end PnestULC
