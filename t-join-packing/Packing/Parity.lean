module

public import Packing.Uncross

/-! Doble conteo de los extremos, con multiplicidad dos para los lazos. -/
@[expose] public section
namespace TJoins
open Finset
open scoped symmDiff
variable {V E : Type*} [DecidableEq V]

theorem mod_sum {α : Type*} (A : Finset α) (f g : α → ℕ)
    (h : ∀ a ∈ A, f a % 2 = g a % 2) :
    (∑ a ∈ A, f a) % 2 = (∑ a ∈ A, g a) % 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h₁ := h a (mem_insert_self _ _)
    have h₂ := ih (fun b hb => h b (mem_insert_of_mem hb))
    omega

def demand (T X : Finset V) : ℕ := (X ∩ T).card

theorem demand_sum (T X : Finset V) : demand T X = ∑ v ∈ X, bit (v ∈ T) := by
  have hf : X ∩ T = X.filter (· ∈ T) := by ext; simp
  unfold demand bit
  rw [hf, ← sum_filter]
  simp

theorem demand_linear (T : Finset V) : LinearParity (demand T) := by
  have h (X : Finset V) : demand T X = ∑ v ∈ T, bit (v ∈ X) := by
    rw [← demand_sum]; simp [demand, inter_comm]
  intro X Y
  rw [h,h,h,← sum_add_distrib]
  apply mod_sum
  intro v _
  by_cases a : v ∈ X <;> by_cases b : v ∈ Y <;> simp [mem_symmDiff,bit,a,b]

private theorem singleton_sum (x : V) (X : Finset V) :
    ∑ y ∈ X, bit (x = y) = bit (x ∈ X) := by
  simp [bit]

theorem count_ends (G : Multi V E) (J : Finset E) (X : Finset V) :
    (∑ e ∈ J, cross G X e) % 2 = (∑ v ∈ X, deg G J v) % 2 := by
  unfold deg
  rw [sum_comm (s := X)]
  apply mod_sum
  intro e _
  rw [sum_add_distrib, singleton_sum, singleton_sum]
  by_cases a : G.a e ∈ X <;> by_cases b : G.b e ∈ X <;> simp [cross,bit,a,b]

theorem join_of_parity (G : Multi V E) (T : Finset V) (J : Finset E)
    (h : ∀ X, (∑ e ∈ J, cross G X e) % 2 = demand T X % 2) :
    isJoin G T J := by
  intro v
  have hh := h {v}
  rw [count_ends, sum_singleton, demand_sum, sum_singleton] at hh
  by_cases hv : v ∈ T <;> simpa [bit,hv] using hh

variable [Fintype E] [Fintype V]

theorem initial {G : Multi V E} {T : Finset V} {k : ℕ}
    (ht : T.card % 2 = 0) (hc : parityCase G T) (hl : Lower G T (2*k)) :
    ∃ p, Good G (demand T) k p := by
  have hp : ∃ p ≤ 1, ∀ X, cut G X % 2 = p * (demand T X % 2) := by
    rcases hc with hc | hc
    · refine ⟨0,by decide,fun X => ?_⟩
      rw [cut,count_ends,Nat.zero_mul]
      have h := mod_sum X (deg G univ) (fun _ => 0) (fun v _ => hc v)
      simpa using h
    · refine ⟨1,by decide,fun X => ?_⟩
      rw [cut,count_ends,one_mul,demand_sum]
      apply mod_sum
      intro v _
      rw [hc v]
      by_cases h : v ∈ T <;> simp [bit,h]
  obtain ⟨p,hp,h⟩ := hp
  refine ⟨p,demand_linear T,by simpa [demand] using ht,hp,h,?_⟩
  intro X hx
  have h₁ := hl X hx
  have h₂ := h X
  rw [hx,mul_one] at h₂
  omega

end TJoins
