module

public import Statement
public import Precios.Bases
public import Precios.Descenso
public import Precios.PreciosOMA
public import Mathlib.Data.Set.Finite.Lemmas

/-! Bérczi, Kakimura y Kobayashi, teorema 2, parte de precios para bases. -/

@[expose] public section

open FinanceDV Set

namespace Precios

variable {α : Type} [Fintype α] {S C D : Set α} {M N : Matroid α}

/-- Un ciclo reduce estrictamente la intersección de las bases comunes.
Los dobles que desaparecen son precisamente los vértices interiores del ciclo. -/
theorem improve_of_cycle (hM : M.E = S) (hN : N.E = S)
    (sM : M.IsStronglyBaseOrderable) (sN : N.IsStronglyBaseOrderable)
    (hCM : M.IsBase C) (hCN : N.IsBase C) (hDM : M.IsBase D) (hDN : N.IsBase D)
    (hcyc : ∃ x, Relation.TransGen (ExchangeEdge M N S C D) x x) :
    ∃ X Y, M.IsBase X ∧ N.IsBase X ∧ M.IsBase Y ∧ N.IsBase Y ∧ X ∩ Y ⊂ C ∩ D := by
  obtain ⟨U, W, ⟨x, hx⟩, hu, hw, hm, hn⟩ := exchange_of_cycle hM hN hCM hDN hcyc
  have left : ((C \ U) ∪ W) ∩ D = (C ∩ D) \ U := by
    ext z
    have h := @hu z
    have g := @hw z
    simp only [mem_union, mem_inter_iff, mem_sdiff] at h g ⊢
    grind only
  have right : C ∩ ((D \ U) ∪ W) = (C ∩ D) \ U := by
    ext z
    have h := @hu z
    have g := @hw z
    simp only [mem_union, mem_inter_iff, mem_sdiff] at h g ⊢
    grind only
  have support : ((C \ U) ∪ W) ∪ D = C ∪ ((D \ U) ∪ W) := by
    ext z
    have h := @hu z
    have g := @hw z
    simp only [mem_union, mem_inter_iff, mem_sdiff] at h g ⊢
    grind only
  obtain ⟨X, Y, hmX, hnX, hmY, hnY, _, hi⟩ :=
    common_decomposition sM sN hm hDM hCN hn support (left.trans right.symm)
  refine ⟨X, Y, hmX, hnX, hmY, hnY, ?_⟩
  rw [hi, left]
  exact ⟨sdiff_subset, fun h => (h (hu hx)).2 hx⟩

/-- En toda pareja de intersección mínima el digrafo es acíclico. -/
theorem acyclic_of_minimum (hM : M.E = S) (hN : N.E = S)
    (sM : M.IsStronglyBaseOrderable) (sN : N.IsStronglyBaseOrderable)
    (hCM : M.IsBase C) (hCN : N.IsBase C) (hDM : M.IsBase D) (hDN : N.IsBase D)
    (hmin : ∀ X Y, M.IsBase X → N.IsBase X → M.IsBase Y → N.IsBase Y →
      (C ∩ D).ncard ≤ (X ∩ Y).ncard) :
    ∀ x, ¬ Relation.TransGen (ExchangeEdge M N S C D) x x := by
  intro x h
  obtain ⟨X, Y, hmX, hnX, hmY, hnY, hlt⟩ :=
    improve_of_cycle hM hN sM sN hCM hCN hDM hDN ⟨x, h⟩
  exact (ncard_lt_ncard hlt).not_ge (hmin X Y hmX hnX hmY hnY)

end Precios

namespace OMA.S_finance_matroid_buyer_pricing

/-- Enunciado de OMA con las dos hipótesis de orden fuerte del teorema 2. -/
theorem main_of_stronglyBaseOrderable : Challenge := by
  classical
  intro α inst S M N hM hN sM sN hpart
  obtain ⟨A, B, ha, hb, hab, hu⟩ := hpart
  have hA : N.dual.IsBase A := by
    have he : N.E \ B = A := by rw [hN, ← hu]; tauto_set
    rw [← he]
    exact hb.compl_isBase_dual
  let P : Set (Set α × Set α) := {b |
    M.IsBase b.1 ∧ N.dual.IsBase b.1 ∧ M.IsBase b.2 ∧ N.dual.IsBase b.2}
  have hP : P.Nonempty := ⟨(A, A), ha, hA, ha, hA⟩
  obtain ⟨⟨C, D⟩, ⟨hc, hc', hd, hd'⟩, hmin⟩ :=
    exists_min_image P (fun b => (b.1 ∩ b.2).ncard) (toFinite P) hP
  have hacyc := Precios.acyclic_of_minimum hM (show N.dual.E = S from hN)
    sM sN.dual hc hc' hd hd'
    (fun X Y hX hX' hY hY' => hmin (X, Y) ⟨hX, hX', hY, hY'⟩)
  exact OMA.R_finance_matroid_buyer_pricing_R1.prices_of_acyclic
    α S M N hM hN C D hc hc' hd hd' hacyc

#print axioms main_of_stronglyBaseOrderable

end OMA.S_finance_matroid_buyer_pricing
