module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Closure

/-!
Extracto de R1.H3 de OMA, @zebramaster, PR 395635, Apache-2.0.
Se adaptaron los imports y se aislaron la relación y los lemas de intercambio.
-/

@[expose] public section

namespace FinanceDV
open scoped Classical
variable {α : Type}

/-- Digrafo de intercambio de dos bases comunes. En la aplicación, el
segundo argumento es el dual del matroide del segundo comprador. -/
def ExchangeEdge (M₁ M₂ : Matroid α) (S C₁ C₂ : Set α) (u v : α) : Prop :=
  (u ∈ C₁ ∩ C₂ ∧ v ∈ S \ (C₁ ∪ C₂) ∧ M₁.IsBase (insert v (C₁ \ {u}))) ∨
  (u ∈ S \ (C₁ ∪ C₂) ∧ v ∈ C₁ ∩ C₂ ∧ M₂.IsBase (insert u (C₂ \ {v})))

/-- Un emparejamiento triangular permite todos los intercambios a la vez. -/
lemma isBase_of_triangular_matching {M : Matroid α} {C : Set α} (hC : M.IsBase C) :
    ∀ {k : ℕ} (e f : Fin k → α),
      Function.Injective e → Function.Injective f →
      (∀ i, e i ∈ C) → (∀ i, f i ∈ M.E \ C) →
      (∀ i, M.IsBase (insert (f i) (C \ {e i}))) →
      (∀ i j : Fin k, j < i → ¬ M.IsBase (insert (f i) (C \ {e j}))) →
      M.IsBase ((C \ Set.range e) ∪ Set.range f)
  | 0, e, f, _, _, _, _, _, _ => by
    simpa [Set.range_eq_empty] using hC
  | k + 1, e, f, he_inj, hf_inj, heC, hfEC, hdiag, htri => by
    let e' : Fin k → α := fun i => e i.castSucc
    let f' : Fin k → α := fun i => f i.castSucc
    have hIH : M.IsBase ((C \ Set.range e') ∪ Set.range f') :=
      isBase_of_triangular_matching hC e' f'
        (he_inj.comp (Fin.castSucc_injective k))
        (hf_inj.comp (Fin.castSucc_injective k))
        (fun i => heC i.castSucc)
        (fun i => hfEC i.castSucc)
        (fun i => hdiag i.castSucc)
        (fun i j hji => htri i.castSucc j.castSucc hji)
    let C' : Set α := (C \ Set.range e') ∪ Set.range f'
    have hfk_E : f (Fin.last k) ∈ M.E := (hfEC (Fin.last k)).1
    have hfk_nC : f (Fin.last k) ∉ C := (hfEC (Fin.last k)).2
    have hfk_nC' : f (Fin.last k) ∉ C' := by
      rintro (⟨h, _⟩ | ⟨j, hj⟩)
      · exact hfk_nC h
      · exact absurd (hf_inj hj) (Fin.castSucc_ne_last j)
    have hek_C' : e (Fin.last k) ∈ C' :=
      Or.inl ⟨heC (Fin.last k), by
        rintro ⟨j, hj⟩
        exact absurd (he_inj hj) (Fin.castSucc_ne_last j)⟩
    have hfk_clC : f (Fin.last k) ∈ M.closure C := by
      rw [hC.closure_eq]; exact hfk_E
    have hfk_clC' : f (Fin.last k) ∈ M.closure C' := by
      rw [hIH.closure_eq]; exact hfk_E
    have hK_circ : M.IsCircuit (M.fundCircuit (f (Fin.last k)) C) :=
      hC.indep.fundCircuit_isCircuit hfk_clC hfk_nC
    -- `M.fundCircuit (f (Fin.last k)) C ⊆ insert (f (Fin.last k)) C'`
    have hK_sub : M.fundCircuit (f (Fin.last k)) C ⊆ insert (f (Fin.last k)) C' := by
      intro x hxK
      rcases M.fundCircuit_subset_insert (f (Fin.last k)) C hxK with rfl | hxC
      · exact Set.mem_insert _ _
      · apply Set.mem_insert_of_mem
        apply Or.inl
        refine ⟨hxC, ?_⟩
        rintro ⟨j, hj⟩
        have hx_ne : x ≠ f (Fin.last k) := fun h => hfk_nC (h ▸ hxC)
        have hind : M.Indep (insert (f (Fin.last k)) C \ {e j.castSucc}) :=
          (hC.indep.mem_fundCircuit_iff hfk_clC hfk_nC).mp (by
            have : e j.castSucc = x := hj
            rw [this]; exact hxK)
        have hbase : M.IsBase (insert (f (Fin.last k)) (C \ {e j.castSucc})) := by
          have hne : f (Fin.last k) ≠ e j.castSucc := fun h => hfk_nC (h ▸ heC j.castSucc)
          have hb := hC.exchange_isBase_of_indep' (heC j.castSucc) hfk_nC hind
          rwa [← Set.insert_sdiff_singleton_comm hne] at hb
        exact htri (Fin.last k) j.castSucc (Fin.castSucc_lt_last j) hbase
    have hK_eq : M.fundCircuit (f (Fin.last k)) C = M.fundCircuit (f (Fin.last k)) C' :=
      hK_circ.eq_fundCircuit_of_subset hIH.indep hK_sub
    have hek_in_K : e (Fin.last k) ∈ M.fundCircuit (f (Fin.last k)) C := by
      rw [hC.indep.mem_fundCircuit_iff hfk_clC hfk_nC]
      have hne : f (Fin.last k) ≠ e (Fin.last k) := fun h => hfk_nC (h ▸ heC (Fin.last k))
      rw [← Set.insert_sdiff_singleton_comm hne]
      exact (hdiag (Fin.last k)).indep
    have hek_in_K' : e (Fin.last k) ∈ M.fundCircuit (f (Fin.last k)) C' := hK_eq ▸ hek_in_K
    have hind_swap : M.Indep (insert (f (Fin.last k)) C' \ {e (Fin.last k)}) :=
      (hIH.indep.mem_fundCircuit_iff hfk_clC' hfk_nC').mp hek_in_K'
    have hbase_swap : M.IsBase (insert (f (Fin.last k)) (C' \ {e (Fin.last k)})) := by
      have hne : f (Fin.last k) ≠ e (Fin.last k) := fun h => hfk_nC (h ▸ heC (Fin.last k))
      have hb := hIH.exchange_isBase_of_indep' hek_C' hfk_nC' hind_swap
      rwa [← Set.insert_sdiff_singleton_comm hne] at hb
    have hset_eq : insert (f (Fin.last k)) (C' \ {e (Fin.last k)}) =
        (C \ Set.range e) ∪ Set.range f := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_range, C', e', f']
      constructor
      · rintro (rfl | ⟨⟨hxC, hne⟩ | ⟨j, rfl⟩, hne_ek⟩)
        · exact Or.inr ⟨Fin.last k, rfl⟩
        · apply Or.inl
          refine ⟨hxC, ?_⟩
          rintro ⟨i, hi⟩
          revert hi
          refine Fin.lastCases ?_ ?_ i
          · intro h; exact hne_ek h.symm
          · intro j hj; exact hne ⟨j, hj⟩
        · exact Or.inr ⟨j.castSucc, rfl⟩
      · rintro (⟨hxC, hne⟩ | ⟨i, rfl⟩)
        · apply Or.inr
          refine ⟨Or.inl ⟨hxC, ?_⟩, ?_⟩
          · rintro ⟨j, hj⟩; exact hne ⟨j.castSucc, hj⟩
          · intro hx; exact hne ⟨Fin.last k, hx.symm⟩
        · refine Fin.lastCases ?_ ?_ i
          · exact Or.inl rfl
          · intro j
            apply Or.inr
            refine ⟨Or.inr ⟨j, rfl⟩, ?_⟩
            intro h
            exact hfk_nC' (by
              have : f j.castSucc = e (Fin.last k) := h
              exact (hfEC j.castSucc).2 (this ▸ heC (Fin.last k)) |> False.elim)
    rwa [← hset_eq]

/-- Caso en que el único arco que introduce cada elemento es el de la diagonal. -/
lemma isBase_of_unique_matching {M : Matroid α} {C : Set α} (hC : M.IsBase C)
    {k : ℕ} (e f : Fin k → α)
    (he_inj : Function.Injective e) (hf_inj : Function.Injective f)
    (heC : ∀ i, e i ∈ C) (hfEC : ∀ i, f i ∈ M.E \ C)
    (huniq : ∀ i j : Fin k, M.IsBase (insert (f i) (C \ {e j})) ↔ i = j) :
    M.IsBase ((C \ Set.range e) ∪ Set.range f) :=
  isBase_of_triangular_matching hC e f he_inj hf_inj heC hfEC
    (fun i => (huniq i i).mpr rfl)
    (fun i j hji h => absurd ((huniq i j).mp h) (ne_of_gt hji))

end FinanceDV
