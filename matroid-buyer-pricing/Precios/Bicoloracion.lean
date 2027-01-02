module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Function.Iterate

/-! Dos emparejamientos perfectos en los mismos vértices tienen una bicoloración común. -/

@[expose] public section

namespace Precios

open Set Function

variable {α : Type*} {V : Set α}

/-- La función pareja solo tiene condiciones en el conjunto de vértices. -/
structure Matching (V : Set α) where
  mate : α → α
  closed : MapsTo mate V V
  undo : ∀ x ∈ V, mate (mate x) = x
  free : ∀ x ∈ V, mate x ≠ x

namespace Matching

variable (p q : Matching V)

private lemma injective : InjOn p.mate V :=
  fun x hx y hy h => (p.undo x hx).symm.trans ((congrArg p.mate h).trans (p.undo y hy))

/-- Avanzar dos aristas nunca lleva al vecino por la primera arista.
En el paso inductivo se recortan dos aristas por cada extremo. -/
private lemma no_return : ∀ (n : ℕ) (x : α), x ∈ V →
    (q.mate ∘ p.mate)^[n] x ≠ p.mate x
  | 0, x, hx => (p.free x hx).symm
  | 1, x, hx => q.free _ (p.closed hx)
  | n + 2, x, hx => by
    let T := q.mate ∘ p.mate
    have hT : MapsTo T V V := q.closed.comp p.closed
    have hinj : InjOn T V := q.injective.comp p.injective p.closed
    intro h
    apply no_return n (T x) (hT hx)
    apply hinj (hT.iterate n (hT hx)) (p.closed (hT hx))
    calc
      T (T^[n] (T x)) = T^[n+2] x := by
        rw [iterate_succ_apply, iterate_succ_apply']
      _ = p.mate x := h
      _ = T (p.mate (T x)) := by
        change _ = q.mate (p.mate (p.mate (T x)))
        rw [p.undo _ (hT hx)]
        exact (q.undo _ (p.closed hx)).symm

private def orbit (x : α) : Set α := range fun n : ℕ => (q.mate ∘ p.mate)^[n] x

private lemma orbit_step [Finite α] (x : α) (hx : x ∈ V) :
    orbit p q (q.mate (p.mate x)) = orbit p q x := by
  let T := q.mate ∘ p.mate
  have hT : MapsTo T V V := q.closed.comp p.closed
  have hsub : orbit p q x ⊆ V := by
    rintro _ ⟨n, rfl⟩
    exact hT.iterate n hx
  refine eq_of_subset_of_ncard_le ?_ ?_ (toFinite _)
  · rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  · apply ncard_le_ncard_of_injOn T _ ((q.injective.comp p.injective p.closed).mono hsub)
    rintro _ ⟨n, rfl⟩
    exact ⟨n, (iterate_succ_apply' T n x).trans rfl⟩

/-- Se comparan las dos órbitas que alternan en cada componente. Una pareja
común a ambos emparejamientos da dos órbitas de un solo vértice. -/
theorem bicolor [Fintype α] :
    ∃ K : Set α, (∀ x ∈ V, p.mate x ∈ K ↔ x ∉ K) ∧
                 (∀ x ∈ V, q.mate x ∈ K ↔ x ∉ K) := by
  classical
  let label := Fintype.equivFin (Set α)
  let a := fun x => label (orbit p q x)
  have hne (x : α) (hx : x ∈ V) : a x ≠ a (p.mate x) := by
    intro h
    have he := label.injective h
    have hm : p.mate x ∈ orbit p q x := he.symm ▸
      (show p.mate x ∈ orbit p q (p.mate x) from ⟨0, rfl⟩)
    obtain ⟨n, hn⟩ := hm
    exact no_return p q n x hx hn
  have heq (x : α) (hx : x ∈ V) : a (q.mate x) = a (p.mate x) := by
    have h := orbit_step p q (p.mate x) (p.closed hx)
    rw [p.undo x hx] at h
    exact congrArg label h
  refine ⟨{x | a x < a (p.mate x)}, ?_, ?_⟩
  · intro x hx
    simp only [mem_ofPred_eq, p.undo x hx, not_lt]
    exact (lt_iff_le_and_ne).trans (and_iff_left (hne x hx).symm)
  · intro x hx
    simp only [mem_ofPred_eq, heq x hx, ← heq (q.mate x) (q.closed hx), q.undo x hx, not_lt]
    exact (lt_iff_le_and_ne).trans (and_iff_left (hne x hx).symm)

end Matching
end Precios
