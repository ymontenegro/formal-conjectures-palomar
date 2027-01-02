module

public import Packing.Split
public import Packing.Trees

/-! Contracción y expansión. Los vértices identificados que quedan sin usar son aislados. -/
@[expose] public section
namespace TJoins
open Finset
open scoped symmDiff
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : Multi V E} {D : Finset V → ℕ} {k p : ℕ} {X : Finset V}

def pull (f : V → V) (Y : Finset V) := univ.filter (fun v => f v ∈ Y)

def imageGraph (G : Multi V E) (f : V → V) : Multi V E :=
  ⟨fun e => f (G.a e), fun e => f (G.b e)⟩

omit [Fintype E] in
theorem cross_image (f : V → V) (Y : Finset V) (e : E) :
    cross (imageGraph G f) Y e = cross G (pull f Y) e := by
  by_cases a : f (G.a e) ∈ Y <;> by_cases b : f (G.b e) ∈ Y <;>
    simp [cross,bit,pull,imageGraph,a,b]

theorem image_good (hg : Good G D k p) (f : V → V) :
    Good (imageGraph G f) (D ∘ pull f) k p := by
  have hc (Y) : cut (imageGraph G f) Y = cut G (pull f Y) :=
    sum_congr rfl fun e _ => cross_image f Y e
  refine ⟨?_,?_,hg.small,fun Y => by rw [hc]; exact hg.parity _,?_⟩
  · intro A B
    have he : pull f (A ∆ B) = pull f A ∆ pull f B := by ext; simp [pull,mem_symmDiff]
    simp only [Function.comp_apply,he]
    exact hg.linear _ _
  · simpa [pull] using hg.total
  · intro Y hy
    rw [hc]
    exact hg.bound _ hy

def collapse (X : Finset V) (z v : V) : V := if v ∈ X then z else v

omit [Fintype V] in
theorem smaller_image {z w : V} (hz : z ∈ X) (hw : w ∈ X) (hne : z ≠ w)
    (hk : 0 < k) (hb : InternalTrees G X k) :
    (live (imageGraph G (collapse X z))).card < (live G).card := by
  obtain ⟨B,hB,_,ht⟩ := hb
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨e,he,hc⟩ := ht i {z} z w hz hw (by simp) (by simp [hne.symm])
  obtain ⟨ha,hb⟩ := hB i e he
  apply card_lt_card
  constructor
  · intro d hd
    exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hd).2 (congrArg (collapse X z) h)⟩
  · intro h
    have hstar : e ∈ star G z := mem_filter.mpr ⟨mem_univ _,hc⟩
    have hbad := (mem_filter.mp (h (star_live hstar))).2
    simp [imageGraph,collapse,ha,hb] at hbad

theorem expand {z : V} (hz : z ∈ X) (hb : InternalTrees G X k)
    (hc : Covers (imageGraph G (collapse X z)) (D ∘ pull (collapse X z)) k) :
    Covers G D k := by
  classical
  obtain ⟨B,hB,hd,ht⟩ := hb
  obtain ⟨C,hC,hd'⟩ := hc
  let R (e : E) := G.a e ∈ X ∧ G.b e ∈ X
  let A (i : Fin k) := univ.filter fun e => if R e then e ∈ B i else e ∈ C i
  have add (i : Fin k) (e : E) (he : e ∈ B i) : e ∈ A i :=
    mem_filter.mpr ⟨mem_univ _,by simpa [show R e from hB i e he] using he⟩
  refine ⟨A,?_,?_⟩
  · intro i Y hy
    by_cases hv : ∀ v ∈ X, (v ∈ Y ↔ z ∈ Y)
    · have he : pull (collapse X z) Y = Y := by
        ext v
        rw [pull,mem_filter, and_iff_right (mem_univ _)]
        by_cases h : v ∈ X
        · simp [collapse,h,hv v h]
        · simp [collapse,h]
      obtain ⟨e,hm,hw⟩ := hC i Y (by simpa [he] using hy)
      have hout : ¬ R e := by
        rintro ⟨ha,hb⟩
        simp [cross,bit,collapse,imageGraph,ha,hb] at hw
      refine ⟨e,mem_filter.mpr ⟨mem_univ _,by simpa [hout] using hm⟩,?_⟩
      rwa [cross_image,he] at hw
    · push Not at hv
      obtain ⟨v,hv,hn⟩ := hv
      rcases hn with ⟨a,b⟩ | ⟨a,b⟩
      · obtain ⟨e,he,hw⟩ := ht i Y v z hv hz a b
        exact ⟨e,add i e he,hw⟩
      · obtain ⟨e,he,hw⟩ := ht i Y z v hz hv b a
        exact ⟨e,add i e he,hw⟩
  · intro i j e he he'
    have a := (mem_filter.mp he).2
    have b := (mem_filter.mp he').2
    by_cases hr : R e
    · exact hd i j e (by simpa [hr] using a) (by simpa [hr] using b)
    · exact hd' i j e (by simpa [hr] using a) (by simpa [hr] using b)

end TJoins
