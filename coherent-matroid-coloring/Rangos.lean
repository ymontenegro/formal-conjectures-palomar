module

public import Statement
public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Las dos estimaciones de rango y su suma. -/

@[expose] public section

open Set Matroid

namespace Coherent

variable {α : Type*} {M : Matroid α} [M.Finite] {k : ℕ}

/-- Al añadir cada pieza Bᵢ, el cardinal aumenta a lo sumo en r(A ∪ Bᵢ).
Por submodularidad, el aumento de rango más r(A) también está acotado por r(A ∪ Bᵢ).
Las piezas pueden solaparse. -/
theorem rank_bounds (A : Set α) (B : Fin k → Set α) (hB : ∀ i, M.Indep (B i)) :
    (A ∪ ⋃ i, B i).ncard ≤ A.ncard + ∑ i, M.rk (A ∪ B i) ∧
    M.rk (A ∪ ⋃ i, B i) + k * M.rk A ≤ M.rk A + ∑ i, M.rk (A ∪ B i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let T := A ∪ ⋃ i : Fin k, B i.succ
    have hU : (A ∪ ⋃ i, B i) = T ∪ B 0 := by
      ext x
      simp only [T, mem_union, mem_iUnion, Fin.exists_fin_succ]
      tauto
    obtain ⟨hc, hr⟩ := ih (fun i ↦ B i.succ) (fun i ↦ hB i.succ)
    rw [hU, Fin.sum_univ_succ, Nat.succ_mul]
    constructor
    · have h0 : (B 0).ncard ≤ M.rk (A ∪ B 0) := by
        rw [← (hB 0).rk_eq_ncard]
        exact M.rk_mono subset_union_right
      have hcard := ncard_union_le T (B 0)
      unfold T at *
      omega
    · have hsub := M.rk_submod T (A ∪ B 0)
      have hA : A ⊆ T := subset_union_left
      have hmon := M.rk_mono (subset_inter hA (subset_union_left (t := B 0)))
      rw [← union_assoc, union_eq_self_of_subset_right hA] at hsub
      unfold T at *
      omega

/-- Desigualdad (5) para cualquier subconjunto del conjunto cubierto. -/
theorem Cover.ncard_le {T S : Set α} (h : Cover M T k) (hs : S ⊆ T) :
    S.ncard ≤ k * M.rk S := by
  obtain ⟨F, hF, rfl⟩ := h
  have hU : (⋃ i, S ∩ F i) = S := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
      ⟨i, hx, hi⟩⟩
  have hc := (rank_bounds ∅ (fun i ↦ S ∩ F i) (fun i ↦ (hF i).inter_left S)).1
  simp only [empty_union, ncard_empty, zero_add, hU] at hc
  exact hc.trans <| calc
    _ ≤ ∑ _ : Fin k, M.rk S := Finset.sum_le_sum fun i _ ↦ M.rk_mono inter_subset_left
    _ = _ := by simp

/-- Suma de los rangos disponibles en los k colores originales. -/
noncomputable def sigma (M : Matroid α) (X : Set α) (Z : Fin k → Set α) (S : Set α) : ℕ :=
  ∑ i, M.rk ((S ∩ X) ∪ (S ∩ Z i))

/-- Lemas 3.3–3.5 en forma aditiva. El término k·r(S ∩ X) se cancela al sumar.
El argumento incluye k = 0 y los conjuntos de rango cero. -/
theorem rank_budget {T X : Set α} {Z : Fin k → Set α} (hT : T = X ∪ ⋃ i, Z i)
    (hZ : ∀ i, M.Indep (Z i)) (hc : Cover M T k) {S : Set α} (hs : S ⊆ T) :
    S.ncard ≤ sigma M X Z S + ((k + 1) / 2) * M.rk S := by
  have hU : (S ∩ X) ∪ (⋃ i, S ∩ Z i) = S := by
    rw [← inter_iUnion, ← inter_union_distrib_left, ← hT, inter_eq_self_of_subset_left hs]
  obtain ⟨hcard, hrank⟩ :=
    rank_bounds (S ∩ X) (fun i ↦ S ∩ Z i) (fun i ↦ (hZ i).inter_left S)
  rw [hU] at hcard hrank
  have hS := hc.ncard_le hs
  have hX := hc.ncard_le (inter_subset_left.trans hs : S ∩ X ⊆ T)
  have hm : M.rk (S ∩ X) ≤ M.rk S := M.rk_mono inter_subset_left
  have hb := Nat.mul_le_mul_right (M.rk S) (show k ≤ 2 * ((k + 1) / 2) by omega)
  rw [Nat.mul_assoc] at hb
  unfold sigma
  omega

end Coherent
