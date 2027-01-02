module

public import Rangos
public import PaperLib.Combinatorics.Matroid.FinsetUnion

/-! Criterio de rango para una partición con colores permitidos. -/

@[expose] public section

open Set Matroid

namespace Coherent

variable {α : Type*} {M : Matroid α} {k n : ℕ} {T : Set α}

theorem Part.subset {ι : Type*} {F : ι → Set α} (h : Part T F) (i : ι) : F i ⊆ T :=
  (subset_iUnion F i).trans h.2.ge

/-- Podemos pedir que los independientes que dan una cubierta sean disjuntos. -/
theorem Cover.partition [M.Finite] (h : Cover M T k) :
    ∃ F : Fin k → Set α, Part T F ∧ ∀ i, M.Indep (F i) := by
  let N : Fin k → Matroid α := fun _ ↦ M
  have hI := (finUnion_indep_iff N).mpr h
  obtain ⟨F, hF, hd, he⟩ := (finUnion_indep_iff_pairwiseDisjoint N).mp hI
  exact ⟨F, ⟨hd, he⟩, hF⟩

/-- Criterio de unión de matroides, también cuando los conjuntos base son distintos. -/
theorem partition_iff_rank (N : Fin n → Matroid α) [∀ i, (N i).Finite]
    (hT : T ⊆ ⋃ i, (N i).E) :
    (∃ P : Fin n → Set α, Part T P ∧ ∀ i, (N i).Indep (P i)) ↔
      ∀ S ⊆ T, S.ncard ≤ ∑ i, (N i).rk S := by
  have hE : T ⊆ (finUnion N).E := by rwa [finUnion_ground]
  have hf := (finUnion N).ground_finite.subset hE
  constructor
  · rintro ⟨P, ⟨hd, he⟩, hp⟩ S hs
    have hI := (finUnion_indep_iff_pairwiseDisjoint N).mpr ⟨P, hp, hd, he⟩
    have h := finUnion_rk_le N (X := S) (A := S) (subset_inter Subset.rfl (hs.trans hT))
    rwa [inter_eq_self_of_subset_left (hs.trans hT), Set.sdiff_self, ncard_empty,
      add_zero, (hI.subset hs).rk_eq_ncard] at h
  · intro h
    obtain ⟨S, hs, he⟩ := exists_finUnion_rk_eq N T
    rw [inter_eq_self_of_subset_left hT] at hs he
    have hr := h S hs
    have hc := ncard_sdiff_add_ncard_of_subset hs hf
    have hI : (finUnion N).Indep T := by
      rw [← nullity_eq_zero_iff_indep hE hf, nullity_def, inter_eq_self_of_subset_left hE]
      omega
    obtain ⟨P, hp, hd, hP⟩ := (finUnion_indep_iff_pairwiseDisjoint N).mp hI
    exact ⟨P, ⟨hd, hP⟩, hp⟩

/-- La partición (4), con los k índices originales seguidos por los b nuevos. -/
def Permitted (M : Matroid α) (T X : Set α) (Z : Fin k → Set α) (b : ℕ) : Prop :=
  ∃ P : Fin (k + b) → Set α, Part T P ∧ (∀ i, M.Indep (P i)) ∧
    ∀ i : Fin k, P (Fin.castAdd b i) ⊆ X ∪ Z i

/-- Parte existencial del lema 3.2, para cualquier número de colores adicionales. -/
theorem permitted_iff (M : Matroid α) {X : Set α} {Z : Fin k → Set α}
    (hk : 1 ≤ k) (hf : T.Finite) (hT : T = X ∪ ⋃ i, Z i) (b : ℕ) :
    Permitted M T X Z b ↔ ∀ S ⊆ T, S.ncard ≤ sigma M X Z S + b * M.rk S := by
  let R := Fin.append (fun i ↦ X ∪ Z i) (fun _ : Fin b ↦ T)
  let N := fun i ↦ M ↾ R i
  have hR (i) : R i ⊆ T := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [R, Fin.append_left]
      rw [hT]
      exact union_subset_union_right _ (subset_iUnion Z j)
    · simp [R]
  let _ : ∀ i, (N i).Finite := fun i ↦ restrict_finite (hf.subset (hR i))
  have hE : T ⊆ ⋃ i, (N i).E := by
    intro e he
    rw [hT] at he
    obtain ⟨i, hi⟩ : ∃ i, e ∈ X ∪ Z i := by
      rcases he with hx | hz
      · exact ⟨⟨0, hk⟩, Or.inl hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        exact ⟨i, Or.inr hi⟩
    exact mem_iUnion.mpr ⟨Fin.castAdd b i, by simpa [N, R] using hi⟩
  have hsum (S : Set α) (hs : S ⊆ T) :
      (∑ i, (N i).rk S) = sigma M X Z S + b * M.rk S := by
    rw [Fin.sum_univ_add]
    simp only [N, R, Fin.append_left, Fin.append_right, restrict_rk_eq',
      inter_union_distrib_left, inter_eq_self_of_subset_left hs, sigma, Fin.sum_const, smul_eq_mul]
  have hiff : (∀ S ⊆ T, S.ncard ≤ ∑ i, (N i).rk S) ↔
      (∀ S ⊆ T, S.ncard ≤ sigma M X Z S + b * M.rk S) :=
    forall_congr' fun S ↦ forall_congr' fun hs ↦ by rw [hsum S hs]
  rw [← hiff, ← partition_iff_rank N hE]
  constructor
  · rintro ⟨P, hP, hi, hp⟩
    refine ⟨P, hP, fun i ↦ restrict_indep_iff.mpr ⟨hi i, ?_⟩⟩
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa only [R, Fin.append_left] using hp j
    · simpa only [R, Fin.append_right] using hP.subset (Fin.natAdd k j)
  · rintro ⟨P, hP, hi⟩
    refine ⟨P, hP, fun i ↦ (hi i).of_restrict, fun j ↦ ?_⟩
    simpa only [N, R, restrict_ground_eq, Fin.append_left] using
      (hi (Fin.castAdd b j)).subset_ground

theorem permitted_of_cover [M.Finite] {X : Set α} {Z : Fin k → Set α} (hk : 1 ≤ k)
    (hf : T.Finite) (hT : T = X ∪ ⋃ i, Z i) (hZ : ∀ i, M.Indep (Z i)) (hc : Cover M T k) :
    Permitted M T X Z ((k + 1) / 2) :=
  (permitted_iff M hk hf hT _).mpr fun _ hs ↦ rank_budget hT hZ hc hs

end Coherent
