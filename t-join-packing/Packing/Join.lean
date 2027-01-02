module

public import Packing.Split
public import Packing.Parity

/-! De un conjunto que intersecta cada T-corte a un T-join, por eliminación módulo dos. -/
@[expose] public section
namespace TJoins
open Finset
open scoped symmDiff
variable {V E : Type*} [DecidableEq V] {G : Multi V E} {D : Finset V → ℕ}

theorem cross_linear (G : Multi V E) (e : E) (X Y : Finset V) :
    cross G (X ∆ Y) e % 2 = (cross G X e + cross G Y e) % 2 := by
  by_cases h : G.a e ∈ X <;> by_cases j : G.b e ∈ X <;>
    by_cases m : G.a e ∈ Y <;> by_cases n : G.b e ∈ Y <;>
    simp [cross, bit, mem_symmDiff, h, j, m, n]

private theorem cross_cases (G : Multi V E) (X : Finset V) (e : E) :
    cross G X e = 0 ∨ cross G X e = 1 := by
  unfold cross bit
  split <;> simp

private theorem zero_of_miss {C : Finset E} (hh : Hits G D C) {X : Finset V}
    (h : ∀ e ∈ C, cross G X e ≠ 1) : D X % 2 = 0 := by
  by_contra hn
  obtain ⟨e,he,hc⟩ := hh X (by omega)
  exact h e he hc

/-- Cada paso descarta la etiqueta e, o la reserva y suma su columna a la demanda. -/
theorem extract {C : Finset E} (hl : LinearParity D) (hh : Hits G D C) :
    ∃ J ⊆ C, ∀ X, (∑ e ∈ J, cross G X e) % 2 = D X % 2 := by
  classical
  induction C using Finset.strongInductionOn generalizing D with
  | _ C ih =>
    by_cases hn : C.Nonempty
    · obtain ⟨e,he⟩ := hn
      by_cases h : Hits G D (C.erase e)
      · obtain ⟨J,hJ,hp⟩ := ih _ (erase_ssubset he) hl h
        exact ⟨J,hJ.trans (erase_subset _ _),hp⟩
      unfold Hits at h
      push Not at h
      obtain ⟨Y,hy,hY⟩ := h
      have hf : cross G Y e = 1 := by
        obtain ⟨f,hf,hc⟩ := hh Y hy
        by_cases hfe : f = e
        · rwa [← hfe]
        exact (hY f (mem_erase.mpr ⟨hfe,hf⟩) hc).elim
      let D' := fun X => D X + cross G X e
      have hl' : LinearParity D' := by
        intro X Z
        have h₁ := hl X Z
        have h₂ := cross_linear G e X Z
        unfold D'
        omega
      have hh' : Hits G D' (C.erase e) := by
        intro X hx
        by_contra! hm
        have hc : cross G X e = 1 := by
          by_contra he'
          have hz : D X % 2 = 0 := by
            apply zero_of_miss hh
            intro f hf
            by_cases hfe : f = e
            · rwa [hfe]
            exact hm f (mem_erase.mpr ⟨hfe,hf⟩)
          have := cross_cases G X e
          unfold D' at hx
          omega
        have hz : D (X ∆ Y) % 2 = 0 := by
          apply zero_of_miss hh
          intro f hfc
          have ho := cross_linear G f X Y
          by_cases hfe : f = e
          · subst f
            omega
          have hm' := mem_erase.mpr ⟨hfe,hfc⟩
          have h₁ := (cross_cases G X f).resolve_right (hm f hm')
          have h₂ := (cross_cases G Y f).resolve_right (hY f hm')
          omega
        have := hl X Y
        unfold D' at hx
        omega
      obtain ⟨J,hJ,hp⟩ := ih _ (erase_ssubset he) hl' hh'
      refine ⟨insert e J,insert_subset he (hJ.trans (erase_subset _ _)),fun X => ?_⟩
      rw [sum_insert (fun h => notMem_erase _ _ (hJ h))]
      have ho := hp X
      unfold D' at ho
      omega
    · refine ⟨∅,empty_subset _,fun X => ?_⟩
      rw [zero_of_miss hh (X := X) (fun e he => (hn ⟨e,he⟩).elim)]
      simp

theorem packed_of_covers {k : ℕ} {T : Finset V} (h : Covers G (demand T) k) :
    Packed G T k := by
  obtain ⟨C,hC,hd⟩ := h
  choose J hJ hp using fun i => extract (demand_linear T) (hC i)
  refine ⟨J,fun i => join_of_parity G T (J i) (hp i),?_⟩
  intro i j hij
  exact disjoint_left.mpr fun {e} he he' => hij (hd i j e (hJ i he) (hJ j he'))

end TJoins
