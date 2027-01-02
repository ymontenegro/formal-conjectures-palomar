module

public import WeightedCover

/-! # Restar copias de una clique y conservar todos los óptimos anteriores -/

@[expose] public section
namespace CFS.Graph
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G : SimpleGraph V} {w : V → ℕ} {k : ℕ} {Q : Finset V}

/-- Máximo restringido a conjuntos independientes que no tocan Q. -/
private lemma avoiding_max (G : SimpleGraph V) (w : V → ℕ) (Q : Finset V) :
    ∃ J : Finset V, G.IsIndepSet (J : Set V) ∧ hits Q J = 0 ∧
      ∀ I : Finset V, G.IsIndepSet (I : Set V) → hits Q I = 0 →
        ∑ v ∈ I, w v ≤ ∑ v ∈ J, w v := by
  classical
  let s := univ.filter fun I : Finset V => G.IsIndepSet (I : Set V) ∧ hits Q I = 0
  have hs : ∅ ∈ s := by simp [s, hits, SimpleGraph.IsIndepSet]
  obtain ⟨J, hj, h⟩ := s.exists_max_image (fun I => ∑ v ∈ I, w v) ⟨_, hs⟩
  exact ⟨J, (mem_filter.mp hj).2.1, (mem_filter.mp hj).2.2,
    fun I hi he => h I (mem_filter.mpr ⟨mem_univ _, hi, he⟩)⟩

/-- Al restar k − b copias, donde b es el máximo que evita Q, el nuevo
máximo es b. El truncamiento en cero permite que el cubrimiento sea excedentario. -/
theorem residual (hm : Maximum G w k) (hQ : G.IsClique (Q : Set V))
    (ht : ∀ I, Best G w k I → hits Q I = 1) :
    ∃ (u : V → ℕ) (b : ℕ), (∑ v, u v) < ∑ v, w v ∧ b < k ∧ Maximum G u b ∧
      (∀ I, Best G w k I → Best G u b I) ∧ (∃ J, Best G u b J ∧ hits Q J = 0) ∧
      ∀ v, w v ≤ u v + (k - b) * indicator Q v := by
  obtain ⟨J, hj, hmiss, hmax⟩ := avoiding_max G w Q
  let b := ∑ v ∈ J, w v
  have hbk : b < k := by
    apply lt_of_le_of_ne (hm.bound J hj)
    intro he
    exact zero_ne_one (hmiss.symm.trans (ht J ⟨hj, he⟩))
  let u (v : V) := if v ∈ Q then w v - (k - b) else w v
  have hu : ∀ v, u v ≤ w v := by
    intro v
    unfold u
    split <;> omega
  have hcov : ∀ v, w v ≤ u v + (k - b) * indicator Q v := by
    intro v
    by_cases h : v ∈ Q
    · simp [u, indicator, h]
      omega
    · simp [u, indicator, h]
  have hbound : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, u v ≤ b := by
    intro I hi
    by_cases h : ∃ v ∈ I, v ∈ Q
    · obtain ⟨v, hv, hvQ⟩ := h
      have he : G.IsIndepSet (I.erase v : Set V) := by
        exact hi.mono (show (↑(I.erase v) : Set V) ⊆ I from fun _ h => (mem_erase.mp h).2)
      have hdis : hits Q (I.erase v) = 0 := by
        apply hits_zero
        intro x hx hxQ
        obtain ⟨hne, hxI⟩ := mem_erase.mp hx
        exact hi hxI hv hne (hQ hxQ hvQ hne)
      have hrest : ∑ x ∈ I.erase v, u x ≤ b :=
        (sum_le_sum fun x _ => hu x).trans (hmax _ he hdis)
      have hall : w v + ∑ x ∈ I.erase v, u x ≤ k := by
        apply le_trans (Nat.add_le_add_left (sum_le_sum fun x _ => hu x) _)
        rw [add_sum_erase _ _ hv]
        exact hm.bound I hi
      rw [← add_sum_erase _ u hv, show u v = w v - (k - b) from ite_eq_left hvQ]
      omega
    · push Not at h
      exact (sum_le_sum fun x _ => hu x).trans (hmax I hi (hits_zero h))
  have hkeep : ∀ I, Best G w k I → Best G u b I := by
    intro I hi
    refine ⟨hi.1, le_antisymm (hbound I hi.1) ?_⟩
    have h := sum_le_sum (s := I) fun v _ => hcov v
    rw [hi.2, sum_add_distrib, ← mul_sum, ← hits, ht I hi, mul_one] at h
    omega
  have hj' : Best G u b J := by
    refine ⟨hj, sum_congr rfl ?_⟩
    intro v hv
    have h : v ∉ Q := fun h => (hits_pos hv h).ne hmiss.symm
    simp [u, h]
  have hsm : (∑ v, u v) < ∑ v, w v := by
    have hle := fun v (_ : v ∈ univ) => hu v
    apply lt_of_le_of_ne (sum_le_sum hle)
    intro he
    have heq : u = w := funext fun v => (sum_eq_sum_iff_of_le hle).mp he v (mem_univ _)
    obtain ⟨I, hi⟩ := hm.exists_best
    have hi' := (hkeep I hi).2
    rw [heq, hi.2] at hi'
    exact hbk.ne hi'.symm
  exact ⟨u, b, hsm, hbk, ⟨hbound, J, hj'⟩, hkeep, ⟨J, hj', hmiss⟩, hcov⟩

end CFS.Graph
