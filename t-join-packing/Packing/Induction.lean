module

public import Packing.Contract

/-! Inducción fuerte en el número de etiquetas que no son lazos. -/
@[expose] public section
namespace TJoins
open Finset

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable {G : Multi V E} {D : Finset V → ℕ} {k p : ℕ}

def active (G : Multi V E) := univ.filter (fun u => 0 < cut G {u})

theorem active_ends (G : Multi V E) {e : E} (he : G.a e ≠ G.b e) :
    G.a e ∈ active G ∧ G.b e ∈ active G := by
  constructor <;> apply mem_filter.mpr <;> refine ⟨mem_univ _,?_⟩ <;>
    rw [← star_card] <;> apply card_pos.mpr <;> refine ⟨e,?_⟩ <;>
    simp [star,cross,bit,he,he.symm]

theorem active_cut (G : Multi V E) : cut G (active G) = 0 := by
  apply sum_eq_zero
  intro e _
  by_cases h : G.a e = G.b e
  · simp [cross,bit,h]
  obtain ⟨a,b⟩ := active_ends G h
  simp [cross,bit,a,b]

/-- El conjunto activo completo también es candidato. Esto incluye el caso
en que todos sus cortes propios no triviales miden al menos 2k. -/
theorem find_block (hk : 0 < k) (ha : (active G).Nonempty)
    (hd : ∀ u ∈ active G, 2*k ≤ cut G {u}) :
    ∃ X : Finset V, ∃ z ∈ X, ∃ w ∈ X, z ≠ w ∧ InternalTrees G X k := by
  classical
  let F := (active G).powerset.filter fun X => X.Nonempty ∧ cut G X < 2*k
  have hf : (active G) ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ha,
    by rw [active_cut]; omega⟩
  obtain ⟨X,hX,hmin⟩ := exists_min_image F Finset.card ⟨_,hf⟩
  obtain ⟨hs,hn,hx⟩ := mem_filter.mp hX
  have hs' := mem_powerset.mp hs
  have hc : 1 < X.card := by
    by_contra h
    have := card_pos.mpr hn
    obtain ⟨z,rfl⟩ := card_eq_one.mp (by omega : X.card = 1)
    exact (hd z (hs' (mem_singleton_self _))).not_gt hx
  obtain ⟨z,hz,w,hw,hne⟩ := one_lt_card.mp hc
  refine ⟨X,z,hz,w,hw,hne,pack_inside hn hx ?_⟩
  intro Y hy hsub
  by_contra! hsmall
  have hY : Y ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (hsub.1.trans hs'),hy,hsmall⟩
  exact (card_lt_card hsub).not_ge (hmin Y hY)

theorem admissible [DecidableEq E] (hg : Good G D k p) {u : V}
    (hu : D {u} % 2 = 0) {i : E} (hi : i ∈ star G u) :
    ∃ j ∈ star G u, j ≠ i ∧ Good (splitAt G u i j) D k p ∧
      (live (splitAt G u i j)).card < (live G).card ∧
      (Covers (splitAt G u i j) D k → Covers G D k) := by
  obtain ⟨j,hj,hji,hs⟩ := partner hg hu hi
  exact ⟨j,hj,hji,split_good hg hi hj hji hs,split_smaller hi hj hji,lift_split hi hj hji⟩

theorem cover_all {G : Multi V E} {D : Finset V → ℕ} (hg : Good G D k p) : Covers G D k := by
  classical
  by_cases hk : k = 0
  · subst k
    exact ⟨fun _ => ∅,fun i => i.elim0,fun i => i.elim0⟩
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
  by_cases ha : (active G).Nonempty
  · by_cases hd : ∀ u ∈ active G, 2*k ≤ cut G {u}
    · obtain ⟨X,z,hz,w,hw,hne,hb⟩ := find_block hk' ha hd
      have hsm := smaller_image hz hw hne hk' hb
      exact expand hz hb (cover_all (image_good hg (collapse X z)))
    · push Not at hd
      obtain ⟨u,hu,hs⟩ := hd
      have hp : D {u} % 2 = 0 := by
        by_contra h
        have := hg.bound {u} (by omega)
        omega
      have hpos := (mem_filter.mp hu).2
      rw [← star_card] at hpos
      obtain ⟨i,hi⟩ := card_pos.mp hpos
      obtain ⟨j,_,_,hg',hsm,hup⟩ := admissible hg hp hi
      exact hup (cover_all hg')
  · refine ⟨fun _ => ∅,?_,by simp⟩
    intro _ Y hy
    have hzero : cut G Y = 0 := by
      apply sum_eq_zero
      intro e _
      have h : G.a e = G.b e := by
        by_contra hn
        exact ha ⟨_,(active_ends G hn).1⟩
      simp [cross,bit,h]
    have := hg.bound Y hy
    omega
termination_by (live G).card
decreasing_by all_goals exact hsm

end TJoins
