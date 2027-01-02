module

public import Statement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Descruce de los lados ajustados que comparten una arista de la estrella. -/
@[expose] public section
namespace TJoins
open Finset
open scoped symmDiff
variable {V E : Type*} [DecidableEq V] [Fintype E]
variable {G : Multi V E} {D : Finset V → ℕ} {k p : ℕ}

/-- La demanda registra el número de terminales originales en la preimagen del lado. -/
def LinearParity (D : Finset V → ℕ) : Prop :=
  ∀ X Y, D (X ∆ Y) % 2 = (D X + D Y) % 2

structure Good [Fintype V] (G : Multi V E) (D : Finset V → ℕ) (k p : ℕ) : Prop where
  linear : LinearParity D
  total : D univ % 2 = 0
  small : p ≤ 1
  parity : ∀ X, cut G X % 2 = p * (D X % 2)
  bound : ∀ X, D X % 2 = 1 → 2*k + p ≤ cut G X

theorem submod (G : Multi V E) (X Y : Finset V) :
    cut G (X ∩ Y) + cut G (X ∪ Y) ≤ cut G X + cut G Y := by
  unfold cut
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases h : G.a e ∈ X <;> by_cases j : G.b e ∈ X <;>
    by_cases m : G.a e ∈ Y <;> by_cases n : G.b e ∈ Y <;>
    simp [cross, bit, h, j, m, n]

theorem posimod_strict (X Y : Finset V) (i : E)
    (h : G.a i ∈ X ∩ Y ∧ G.b i ∉ X ∪ Y ∨ G.b i ∈ X ∩ Y ∧ G.a i ∉ X ∪ Y) :
    cut G (X \ Y) + cut G (Y \ X) < cut G X + cut G Y := by
  unfold cut
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_lt_sum
  · intro e _
    by_cases a : G.a e ∈ X <;> by_cases b : G.b e ∈ X <;>
      by_cases c : G.a e ∈ Y <;> by_cases d : G.b e ∈ Y <;>
      simp [cross, bit, a, b, c, d]
  · refine ⟨i, mem_univ _, ?_⟩
    simp only [mem_inter, mem_union, not_or] at h
    rcases h with ⟨⟨a,b⟩,c,d⟩ | ⟨⟨a,b⟩,c,d⟩ <;> simp [cross, bit, a, b, c, d]

variable [Fintype V]

def Tight (G : Multi V E) (D : Finset V → ℕ) (k p : ℕ) (u a : V) (X : Finset V) : Prop :=
  u ∉ X ∧ a ∈ X ∧ D X % 2 = 1 ∧ cut G X = 2*k + p

theorem uncross (hg : Good G D k p) {u a : V} {i : E}
    (hi : (G.a i = u ∧ G.b i = a) ∨ (G.a i = a ∧ G.b i = u))
    {X Y : Finset V} (hx : Tight G D k p u a X) (hy : Tight G D k p u a Y) :
    Tight G D k p u a (X ∪ Y) := by
  obtain ⟨hux,hax,hx,cx⟩ := hx
  obtain ⟨huy,hay,hy,cy⟩ := hy
  have hdx := hg.linear X (X ∩ Y)
  have hdy := hg.linear Y (X ∩ Y)
  rw [show X ∆ (X ∩ Y) = X \ Y by ext; simp only [mem_symmDiff, mem_inter, mem_sdiff]; grind] at hdx
  rw [show Y ∆ (X ∩ Y) = Y \ X by ext; simp only [mem_symmDiff, mem_inter, mem_sdiff]; grind] at hdy
  have hi' : D (X ∩ Y) % 2 = 1 := by
    by_contra hn
    have b₁ := hg.bound (X \ Y) (by omega)
    have b₂ := hg.bound (Y \ X) (by omega)
    have hs := posimod_strict (G := G) X Y i (by
      rcases hi with ⟨r,s⟩ | ⟨r,s⟩ <;> simp [r,s,hux,huy,hax,hay])
    omega
  have hu : D (X ∪ Y) % 2 = 1 := by
    have h := hg.linear X (Y \ X)
    rw [show X ∆ (Y \ X) = X ∪ Y by ext; simp only [mem_symmDiff, mem_union, mem_sdiff]; grind] at h
    omega
  refine ⟨by simp [hux,huy], mem_union_left _ hax, hu, ?_⟩
  have a₁ := hg.bound _ hi'
  have a₂ := hg.bound _ hu
  have := submod G X Y
  omega

end TJoins
