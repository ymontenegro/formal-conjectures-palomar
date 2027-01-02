module

public import Packing.Induction
public import Packing.Join

/-! Teorema 1.1 de DeVos y Seymour, primero con una cota cualquiera y luego con el mínimo. -/
@[expose] public section
namespace TJoins

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem packing_of_lower (G : Multi V E) (T : Finset V) (k : ℕ)
    (ht : T.card % 2 = 0) (hc : parityCase G T) (hl : Lower G T (2*k)) :
    Packed G T k := by
  obtain ⟨_,hg⟩ := initial ht hc hl
  exact packed_of_covers (cover_all hg)

theorem devos_seymour : Theorem11 V E := by
  intro G T τ ht hc hτ
  apply packing_of_lower G T _ ht hc
  intro X hx
  exact le_trans (by omega : 2 * (τ / 2) ≤ τ) (hτ.1 X hx)

open Finset

/-- La condición de mínimo es realizable exactamente cuando hay terminales. -/
theorem minimum_iff (G : Multi V E) (T : Finset V) : (∃ τ, Minimum G T τ) ↔ T.Nonempty := by
  classical
  constructor
  · rintro ⟨_,_,X,hX,_⟩
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hX
  rintro ⟨v,hv⟩
  let F := univ.filter fun X : Finset V => (X ∩ T).card % 2 = 1
  have hf : {v} ∈ F := by
    have h : ({v} : Finset V) ∩ T = {v} := inter_eq_left.mpr (singleton_subset_iff.mpr hv)
    simp [F,h]
  obtain ⟨X,hX,hm⟩ := exists_min_image F (cut G) ⟨_,hf⟩
  exact ⟨cut G X,fun Y hy => hm Y (mem_filter.mpr ⟨mem_univ _,hy⟩),X,(mem_filter.mp hX).2,rfl⟩

/-- Formulación literal como conjunto de T-joins distintos. -/
theorem devos_seymour_set (G : Multi V E) (T : Finset V) (τ : ℕ)
    (ht : T.card % 2 = 0) (hc : parityCase G T) (hm : Minimum G T τ) :
    ∃ A : Finset (Finset E), A.card = τ / 2 ∧ (∀ J ∈ A, isJoin G T J) ∧
      (A : Set (Finset E)).PairwiseDisjoint id := by
  classical
  obtain ⟨J,hJ,hd⟩ := devos_seymour (V := V) (E := E) G T τ ht hc hm
  obtain ⟨v,hv⟩ := (minimum_iff G T).mp ⟨_,hm⟩
  have hi : Function.Injective J := by
    intro i j he
    by_contra hij
    have hh : Disjoint (J i) (J j) := hd hij
    rw [← he, Finset.disjoint_self_iff_empty] at hh
    have h := hJ i v
    simp [hh,deg,bit,hv] at h
  refine ⟨univ.image J,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin],?_,?_⟩
  · intro S hS
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    exact hJ i
  · intro S hs R hr hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact hd (fun h => hne (congrArg J h))

#print axioms TJoins.admissible
#print axioms TJoins.packing_of_lower
#print axioms TJoins.devos_seymour
#print axioms TJoins.devos_seymour_set

end TJoins
