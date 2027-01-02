module

public import Particion
public import Mathlib.Tactic.TautoSet

/-! Reconstrucción de las clases y reducción al caso de marcas disjuntas. -/

@[expose] public section

open Set Matroid
open scoped Function

universe u
namespace Coherent

variable {α : Type u} {M : Matroid α} {k b n : ℕ} {X Y A B : Set α}

/-- Reunir por índice dos particiones de conjuntos disjuntos. -/
theorem Part.glue {ι : Type*} {F G : ι → Set α} (hF : Part A F) (hG : Part B G)
    (hd : Disjoint A B) : Part (A ∪ B) (fun i ↦ F i ∪ G i) := by
  constructor
  · intro i j hij
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨hF.1 hij, hd.mono (hF.subset i) (hG.subset j)⟩,
       Set.disjoint_union_right.mpr ⟨hd.symm.mono (hG.subset i) (hF.subset j), hG.1 hij⟩⟩
  · rw [iUnion_union_distrib, ← hF.2, ← hG.2]

/-- Añadir b clases vacías al final. -/
theorem Part.pad {F : Fin k → Set α} (hF : Part A F) (b : ℕ) :
    Part A (Fin.append F (fun _ : Fin b ↦ ∅)) := by
  constructor
  · intro i j
    change i ≠ j → Disjoint (Fin.append F (fun _ : Fin b ↦ ∅) i)
      (Fin.append F (fun _ : Fin b ↦ ∅) j)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
    exact fun h ↦ hF.1 h
  · apply Subset.antisymm
    · rw [hF.2]
      exact iUnion_subset fun i ↦ subset_iUnion_of_subset (Fin.castAdd b i) (by simp)
    · refine iUnion_subset fun i ↦ ?_
      induction i using Fin.addCases
      · simpa only [Fin.append_left] using hF.subset _
      · simp

/-- Lema 3.1. Restauramos los elementos de Y con sus colores originales. -/
theorem restore_Y {F : Fin k → Set α}
    (hY : Y ⊆ M.E) (hd : Disjoint X Y) (hF : Part (M.E \ X) F)
    (hi : ∀ i, M.Indep (F i))
    (hp : Permitted M (M.E \ Y) X (fun i ↦ F i \ Y) b) :
    Coloring M X Y (k + b) := by
  obtain ⟨P, hP, hind, hallow⟩ := hp
  let G := fun i ↦ F i ∩ Y
  have hG : Part Y G := by
    refine ⟨fun i j hij ↦ (hF.1 hij).mono inter_subset_left inter_subset_left, ?_⟩
    unfold G
    rw [← iUnion_inter, ← hF.2]
    tauto_set
  let H := Fin.append G (fun _ : Fin b ↦ ∅)
  have hall := hP.glue (hG.pad b) (by tauto_set)
  rw [show M.E \ Y ∪ Y = M.E by tauto_set] at hall
  refine ⟨fun i ↦ P i ∪ H i, hall, fun i ↦ ?_⟩
  constructor
  · induction i using Fin.addCases with
    | left i =>
      simp only [H, G, Fin.append_left]
      apply (hi i).subset
      rintro e ⟨he, hn⟩
      rcases he with he | he
      · exact ((hallow i he).resolve_left hn).1
      · exact he.1
    | right j =>
      simp only [H, Fin.append_right, union_empty]
      exact (hind _).subset sdiff_subset
  · have hh : H i ⊆ Y := (hG.pad b).subset i
    exact (hind i).subset (by tauto_set)

/-- Algoritmo 1 para X e Y disjuntos, sin el análisis de complejidad. -/
theorem disjoint_case [M.Finite] (hX : X ⊆ M.E) (hY : Y ⊆ M.E)
    (hd : Disjoint X Y) (hk : 1 ≤ k)
    (cx : Cover M (M.E \ X) k) (cy : Cover M (M.E \ Y) k) :
    Coloring M X Y (bound k) := by
  obtain ⟨F, hF, hi⟩ := cx.partition
  have hT : M.E \ Y = X ∪ ⋃ i, F i \ Y := by
    rw [← iUnion_sdiff, ← hF.2]
    tauto_set
  exact restore_Y hY hd hF hi (permitted_of_cover hk M.ground_finite.sdiff hT
    (fun i ↦ (hi i).subset sdiff_subset) cy)

/-- Cada clase de una cubierta de T queda en la restricción a un superconjunto. -/
theorem Cover.restrict {T R : Set α} (h : Cover M T k) (hs : T ⊆ R) :
    Cover (M ↾ R) T k := by
  obtain ⟨F, hi, rfl⟩ := h
  exact ⟨F, fun i ↦ (hi i).indep_restrict_of_subset ((subset_iUnion F i).trans hs), rfl⟩

/-- La intersección de las dos marcas se puede devolver íntegra a un solo color. -/
theorem restore_inter (hX : X ⊆ M.E) (hn : 1 ≤ n)
    (h : Coloring (M ↾ (M.E \ (X ∩ Y))) (X \ Y) (Y \ X) n) :
    Coloring M X Y n := by
  obtain ⟨P, hp, hi⟩ := h
  let j : Fin n := ⟨0, hn⟩
  let G := fun i : Fin n ↦ if i = j then X ∩ Y else ∅
  have hG : Part (X ∩ Y) G := by
    constructor
    · intro i l hil
      change Disjoint (G i) (G l)
      by_cases hij : i = j
      · subst i
        simp [G, Ne.symm hil]
      · simp [G, hij]
    · apply Subset.antisymm
      · exact subset_iUnion_of_subset j (by simp [G])
      · exact iUnion_subset fun i ↦ by unfold G; split <;> simp
  rw [restrict_ground_eq] at hp
  have hall := hp.glue hG (by tauto_set)
  rw [show M.E \ (X ∩ Y) ∪ X ∩ Y = M.E by tauto_set] at hall
  refine ⟨_, hall, fun i ↦ ?_⟩
  have hg := hG.subset i
  exact ⟨(hi i).1.of_restrict.subset (by tauto_set), (hi i).2.of_restrict.subset (by tauto_set)⟩

/-- Reducción de los dos borrados al caso disjunto en la restricción de M. -/
theorem reduce_inter [M.Finite] (hX : X ⊆ M.E) (hY : Y ⊆ M.E) (hk : 1 ≤ k)
    (cx : Cover M (M.E \ X) k) (cy : Cover M (M.E \ Y) k) :
    Coloring M X Y (bound k) := by
  let R := M.E \ (X ∩ Y)
  let _ : (M ↾ R).Finite := restrict_finite M.ground_finite.sdiff
  have hx : X \ Y ⊆ R := by unfold R; tauto_set
  have hy : Y \ X ⊆ R := by unfold R; tauto_set
  have cx' : Cover (M ↾ R) (R \ (X \ Y)) k := by
    rw [show R \ (X \ Y) = M.E \ X by unfold R; tauto_set]
    exact cx.restrict (by unfold R; tauto_set)
  have cy' : Cover (M ↾ R) (R \ (Y \ X)) k := by
    rw [show R \ (Y \ X) = M.E \ Y by unfold R; tauto_set]
    exact cy.restrict (by unfold R; tauto_set)
  exact restore_inter hX (by unfold bound; omega)
    (disjoint_case (M := M ↾ R) hx hy (by tauto_set) hk cx' cy')

/-- Teorema 1.2, parte existencial, para todo matroide de conjunto base finito. -/
theorem main : Challenge.{u} := by
  intro α M _ X Y k hX hY hk cx cy
  exact reduce_inter hX hY hk cx cy

#print axioms Coherent.main

end Coherent
