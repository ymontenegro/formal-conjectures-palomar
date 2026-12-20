/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LovaszEdge.Cuts
public import Mathlib.Data.Fintype.Sum

/-! # Distinct neighbors for repeated terminals -/

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m k : ℕ}

theorem remove_vertices (hg : G.IsKConnected m) (T : Finset V)
    (hk : k + T.card ≤ m) : (G.induce (T : Set V)ᶜ).IsKConnected k := by
  have hs := Set.ncard_compl_add_ncard (T : Set V)
  rw [Nat.card_eq_fintype_card, Set.ncard_coe_finset] at hs
  have hn := hg.1
  refine StableAt.isKConnected ?_ (by omega)
  intro S ht x hx hxt y hy hyt
  have hu : (T ∪ S).card < m := by
    have h := Finset.card_union_le T S
    omega
  have hr := isKConnected_rIn hg hu (u := x) (v := y)
    (by exact fun h => (Finset.mem_union.mp h).elim hx hxt)
    (by exact fun h => (Finset.mem_union.mp h).elim hy hyt)
  exact hr.mono (by intro v; simp)

theorem select_neighbors {ι : Type*} [Fintype ι] (f : ι → V)
    (T : Finset V) (hg : G.IsKConnected m) (hc : T.card + Fintype.card ι ≤ m) :
    ∃ g : ι → V, Function.Injective g ∧ ∀ i, g i ∉ T ∧ G.Adj (f i) (g i) := by
  have h (S : Finset ι) : ∃ g : ι → V, Set.InjOn g (S : Set ι) ∧
      ∀ i ∈ S, g i ∉ T ∧ G.Adj (f i) (g i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, by simp, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨g, hinj, ha⟩ := ih
      let X := T ∪ S.image g
      have hs : S.card < Fintype.card ι := by
        have hs := Finset.card_le_univ (insert i S)
        rw [Finset.card_insert_of_notMem hi] at hs
        exact hs
      have hx : X.card < m := by
        have h1 := Finset.card_union_le T (S.image g)
        have h2 : (S.image g).card ≤ S.card := Finset.card_image_le
        unfold X
        omega
      have hnot : ¬G.neighborSet (f i) ⊆ (X : Set V) := by
        intro he
        have hle := (min_degree hg (f i)).trans (Set.ncard_le_ncard he)
        rw [Set.ncard_coe_finset] at hle
        omega
      obtain ⟨v, hv, hnv⟩ := Set.not_subset.mp hnot
      have hne (j) (hj : j ∈ S) : g j ≠ v := fun he =>
        hnv (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨j, hj, he⟩)))
      refine ⟨fun j => if j = i then v else g j, ?_, ?_⟩
      · intro a ha' b hb' hab
        simp only [Finset.mem_coe, Finset.mem_insert] at ha' hb'
        change (if a = i then v else g a) = (if b = i then v else g b) at hab
        split at hab <;> split at hab
        · exact ‹a = i›.trans ‹b = i›.symm
        · exact (hne b (hb'.resolve_left ‹b ≠ i›) hab.symm).elim
        · exact (hne a (ha'.resolve_left ‹a ≠ i›) hab).elim
        · exact hinj (ha'.resolve_left ‹a ≠ i›) (hb'.resolve_left ‹b ≠ i›) hab
      · intro j hj
        by_cases he : j = i
        · subst j
          simp only
          exact ⟨fun h => hnv (Finset.mem_union.mpr (.inl h)), hv⟩
        · simp only [ite_eq_right he]
          exact ha j ((Finset.mem_insert.mp hj).resolve_left he)
  obtain ⟨g, hinj, ha⟩ := h Finset.univ
  exact ⟨g, fun _ _ => hinj (Finset.mem_univ _) (Finset.mem_univ _),
    fun i => ha i (Finset.mem_univ i)⟩

theorem ports {r : ℕ} (s t : Fin r → V) (T : Finset V) (hg : G.IsKConnected m)
    (hm : 16 * r + T.card ≤ m) :
    ∃ a b : Fin r → ↥((T : Set V)ᶜ),
      (G.induce (T : Set V)ᶜ).IsKConnected (16 * r) ∧
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
      ∀ i, G.Adj (s i) (a i).val ∧ G.Adj (t i) (b i).val := by
  let f : Fin r ⊕ Fin r → V := Sum.elim s t
  have hc : T.card + Fintype.card (Fin r ⊕ Fin r) ≤ m := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨g, hinj, ha⟩ := select_neighbors f T hg hc
  let p (j) : ↥((T : Set V)ᶜ) := ⟨g j, (ha j).1⟩
  have hp : Function.Injective p := fun _ _ h => hinj (congrArg Subtype.val h)
  refine ⟨fun i => p (.inl i), fun i => p (.inr i), remove_vertices hg T hm,
    hp.comp Sum.inl_injective, hp.comp Sum.inr_injective,
    fun i j e => ?_, fun i => ⟨(ha (.inl i)).2, (ha (.inr i)).2⟩⟩
  cases hp e

end LovaszPathRemoval.Edge
