module

public import Packing.Partner

/-! Separación de dos aristas y levantamiento simultáneo de los conectores. -/
@[expose] public section
namespace TJoins
open Finset
open scoped symmDiff
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {G : Multi V E} {D : Finset V → ℕ} {k p : ℕ} {u : V} {i j : E}

def live (G : Multi V E) : Finset E := univ.filter (fun e => G.a e ≠ G.b e)

def Hits (G : Multi V E) (D : Finset V → ℕ) (C : Finset E) : Prop :=
  ∀ X, D X % 2 = 1 → ∃ e ∈ C, cross G X e = 1

def Covers (G : Multi V E) (D : Finset V → ℕ) (k : ℕ) : Prop :=
  ∃ C : Fin k → Finset E, (∀ l, Hits G D (C l)) ∧
    ∀ l m e, e ∈ C l → e ∈ C m → l = m

/-- La etiqueta i pasa al atajo, la j a un lazo inerte. -/
def splitAt (G : Multi V E) (u : V) (i j : E) : Multi V E where
  a e := if e = i then far G u i else if e = j then u else G.a e
  b e := if e = i then far G u j else if e = j then u else G.b e

omit [DecidableEq E] in
theorem star_live (hi : i ∈ star G u) : i ∈ live G := by
  simp only [star, mem_filter, mem_univ, true_and] at hi
  exact mem_filter.mpr ⟨mem_univ _, fun h => by simp [cross, bit, h] at hi⟩

theorem split_smaller (hi : i ∈ star G u) (hj : j ∈ star G u) (hji : j ≠ i) :
    (live (splitAt G u i j)).card < (live G).card := by
  apply card_lt_card
  constructor
  · intro e he
    by_cases h : e = i
    · exact h.symm ▸ star_live hi
    by_cases h' : e = j
    · exact h'.symm ▸ star_live hj
    exact mem_filter.mpr ⟨mem_univ _,by simpa [splitAt,h,h'] using (mem_filter.mp he).2⟩
  · intro h
    have hx := (mem_filter.mp (h (star_live hj))).2
    simp [splitAt,hji] at hx

omit [DecidableEq E] in
theorem cross_star (hi : i ∈ star G u) (X : Finset V) :
    cross G X i = bit (¬ (u ∈ X ↔ far G u i ∈ X)) := by
  rcases (ends hi).1 with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [cross,bit,a,b,iff_comm]

private theorem sum_two (f : E → ℕ) (hji : j ≠ i) :
    (∑ e, f e) = (∑ e ∈ (univ.erase i).erase j, f e) + f j + f i := by
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨hji,mem_univ _⟩),sum_erase_add _ _ (mem_univ _)]

theorem effect (hi : i ∈ star G u) (hj : j ∈ star G u) (hji : j ≠ i) (X : Finset V) :
    cut G X = cut (splitAt G u i j) X ∨
      (cut G X = cut (splitAt G u i j) X + 2 ∧ cross G X i = 1 ∧ cross G X j = 1) := by
  let F := (univ.erase i).erase j
  have he : ∑ e ∈ F, cross (splitAt G u i j) X e = ∑ e ∈ F, cross G X e := by
    apply sum_congr rfl
    intro e he
    obtain ⟨a,h⟩ := mem_erase.mp he
    simp [cross,splitAt,a,(mem_erase.mp h).1]
  unfold cut
  rw [sum_two (cross G X) hji, sum_two (cross (splitAt G u i j) X) hji,he,
    cross_star hi, cross_star hj]
  by_cases a : u ∈ X <;> by_cases b : far G u i ∈ X <;> by_cases c : far G u j ∈ X <;>
    simp [cross,bit,splitAt,hji,a,b,c,F]

variable [Fintype V]

theorem split_good (hg : Good G D k p) (hi : i ∈ star G u) (hj : j ∈ star G u) (hji : j ≠ i)
    (hs : ∀ X, Tight G D k p u (far G u i) X → far G u j ∉ X) :
    Good (splitAt G u i j) D k p := by
  refine ⟨hg.linear,hg.total,hg.small,?_,?_⟩
  · intro X
    have := hg.parity X
    rcases effect hi hj hji X with h|⟨h,-⟩ <;> omega
  intro X hX
  have h := hg.bound X hX
  rcases effect hi hj hji X with he|⟨he,ci,cj⟩
  · rwa [← he]
  have hp := hg.parity X
  rw [hX,mul_one] at hp
  have ht : cut G X ≠ 2*k + p := by
    intro ht
    rw [cross_star hi] at ci
    rw [cross_star hj] at cj
    by_cases hx : u ∈ X
    · simp [bit,hx] at ci cj
      have hd := hg.linear univ X
      rw [show univ ∆ X = Xᶜ by ext; simp [mem_symmDiff]] at hd
      have hc : cut G Xᶜ = cut G X := by
        apply sum_congr rfl
        intro e _
        by_cases ha : G.a e ∈ X <;> by_cases hb : G.b e ∈ X <;> simp [cross,bit,ha,hb]
      have := hg.total
      exact hs Xᶜ ⟨by simp [hx],by simp [ci],by omega,hc.trans ht⟩ (by simp [cj])
    · simp [bit,hx] at ci cj
      exact hs X ⟨hx,ci,hX,ht⟩ cj
  omega

omit [Fintype V] in
theorem lift_split (hi : i ∈ star G u) (hj : j ∈ star G u) (hji : j ≠ i)
    (hc : Covers (splitAt G u i j) D k) : Covers G D k := by
  obtain ⟨C,hC,hd⟩ := hc
  let f : E → E := fun e => if e = j then i else e
  refine ⟨fun l => univ.filter (fun e => f e ∈ C l), ?_,
    fun l m e h h' => hd l m _ (mem_filter.mp h).2 (mem_filter.mp h').2⟩
  intro l X hx
  obtain ⟨e,he,hc⟩ := hC l X hx
  by_cases h : e = i
  · subst e
    by_cases h' : cross G X i = 1
    · exact ⟨i,by simp [f,he],h'⟩
    refine ⟨j,by simp [f,he],?_⟩
    rw [cross_star hi] at h'
    rw [cross_star hj]
    simp [cross,splitAt,bit] at hc
    simp [bit] at h' ⊢
    grind
  by_cases h' : e = j
  · simp [cross,splitAt,bit,hji,h'] at hc
  exact ⟨e,by simp [f,h',he],by simpa [cross,splitAt,h,h'] using hc⟩

end TJoins
