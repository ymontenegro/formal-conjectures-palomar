module

public import Packing.Uncross

@[expose] public section
namespace TJoins
open Finset
open scoped symmDiff
variable {V E : Type*} [DecidableEq V] [Fintype E]
variable {G : Multi V E} {D : Finset V → ℕ} {k p : ℕ}

def star (G : Multi V E) (u : V) : Finset E := univ.filter (fun e => cross G {u} e = 1)

def far (G : Multi V E) (u : V) (e : E) := if G.a e = u then G.b e else G.a e

theorem star_card (G : Multi V E) (u : V) : (star G u).card = cut G {u} := by
  unfold star cut
  have h (s : Finset E) : s.card = ∑ _ ∈ s, (1 : ℕ) := by simp
  rw [h, sum_filter]
  apply sum_congr rfl
  intro e _
  unfold cross bit
  split <;> simp


theorem ends {u : V} {i : E} (hi : i ∈ star G u) :
    ((G.a i = u ∧ G.b i = far G u i) ∨ (G.a i = far G u i ∧ G.b i = u)) ∧
      far G u i ≠ u := by
  by_cases h : G.a i = u <;> by_cases j : G.b i = u <;>
    simp [star, cross, bit, far, h, j] at hi ⊢

theorem outside_star {u : V} {X : Finset V} (hx : u ∉ X)
    (ha : ∀ e ∈ star G u, far G u e ∈ X) (hne : (star G u).Nonempty) :
    cut G (insert u X) < cut G X := by
  apply sum_lt_sum
  · intro e _
    have h := ha e
    by_cases a : G.a e = u <;> by_cases b : G.b e = u <;>
      simp [star, far, cross, bit, a, b, hx] at h ⊢ <;> simp_all
  · obtain ⟨e,he⟩ := hne
    refine ⟨e,mem_univ _,?_⟩
    have h := ha e he
    rcases (ends he).1 with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [cross,bit,a,b,h,hx,(ends he).2]

variable [Fintype V]

/-- Una arista fija admite una compañera que no comparte lado ajustado con ella. -/
theorem partner (hg : Good G D k p) {u : V} (hu : D {u} % 2 = 0)
    {i : E} (hi : i ∈ star G u) :
    ∃ j ∈ star G u, j ≠ i ∧ ∀ X, Tight G D k p u (far G u i) X → far G u j ∉ X := by
  classical
  let F := univ.filter (Tight G D k p u (far G u i))
  by_cases hF : F.Nonempty
  · obtain ⟨X,hX,hmax⟩ := exists_max_image F Finset.card hF
    have ht : Tight G D k p u (far G u i) X := (mem_filter.mp hX).2
    have h' : ∃ j ∈ star G u, far G u j ∉ X := by
      by_contra! hn
      have hsm := outside_star ht.1 hn ⟨i,hi⟩
      have hd := hg.linear X {u}
      rw [show X ∆ {u} = insert u X by
        ext v
        by_cases he : v = u <;> simp [mem_symmDiff, he, ht.1]] at hd
      have h₁ := ht.2.2.1
      have h₂ := ht.2.2.2
      have := hg.bound (insert u X) (by omega)
      omega
    obtain ⟨j,hj,hout⟩ := h'
    refine ⟨j,hj,fun h => hout (h ▸ ht.2.1),fun Y hy hmem => ?_⟩
    have ht' := uncross hg (ends hi).1 ht hy
    have he := eq_of_subset_of_card_le (subset_union_left (s₁ := X) (s₂ := Y))
      (hmax _ (mem_filter.mpr ⟨mem_univ _,ht'⟩))
    exact hout (he.symm ▸ mem_union_right X hmem)
  · have hm : 1 < (star G u).card := by
      have hp := card_pos.mpr (show (star G u).Nonempty from ⟨i,hi⟩)
      have he := hg.parity {u}
      rw [hu, Nat.mul_zero, ← star_card] at he
      omega
    obtain ⟨j,hj,hne⟩ := exists_mem_ne hm i
    exact ⟨j,hj,hne,fun X h _ => hF ⟨X, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩

end TJoins
