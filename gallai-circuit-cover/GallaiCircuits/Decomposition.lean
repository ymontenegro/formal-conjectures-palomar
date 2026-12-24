/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GallaiCircuits.Weights
public import Mathlib.Data.Fintype.Card

/-!
# Integer circulations

Balance of walks, and decomposition of a nonnegative integer circulation into circuits.
-/

@[expose] public section

namespace Gallai

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_count_out (l : List (V × V)) (p : V) :
    ∑ v, (l.count (p, v) : ℤ) = (l.map Prod.fst).count p := by
  induction l with
  | nil => simp
  | cons s l ih =>
    obtain ⟨a, b⟩ := s
    simp only [List.count_cons, List.map_cons, Nat.cast_add, sum_add_distrib, ih, beq_iff_eq,
      Prod.mk.injEq]
    by_cases h : a = p <;> simp [h]

theorem sum_count_in (l : List (V × V)) (p : V) :
    ∑ v, (l.count (v, p) : ℤ) = (l.map Prod.snd).count p := by
  induction l with
  | nil => simp
  | cons s l ih =>
    obtain ⟨a, b⟩ := s
    simp only [List.count_cons, List.map_cons, Nat.cast_add, sum_add_distrib, ih, beq_iff_eq,
      Prod.mk.injEq]
    by_cases h : b = p <;> simp [h]

omit [Fintype V] in
theorem walk_balance {x y : V} {l : List (V × V)} (h : Walk x l y) (p : V) :
    ((l.map Prod.fst).count p : ℤ) + (if y = p then 1 else 0)
      = (l.map Prod.snd).count p + (if x = p then 1 else 0) := by
  induction l generalizing x with
  | nil => cases h; simp
  | cons s l ih =>
    have h1 := ih h.2
    have h0 : s.1 = x := h.1
    subst h0
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    push_cast
    linarith

theorem closed_balance {x : V} {l : List (V × V)} (h : Walk x l x) (p : V) :
    ∑ v, (l.count (p, v) : ℤ) = ∑ v, (l.count (v, p) : ℤ) := by
  rw [sum_count_out, sum_count_in]
  linarith [walk_balance h p]

theorem sum_count_mul (w : V → V → ℤ) (l : List (V × V)) :
    ∑ u, ∑ v, (l.count (u, v) : ℤ) * w u v = wt w l := by
  induction l with
  | nil => simp [wt]
  | cons s l ih =>
    obtain ⟨a, b⟩ := s
    simp only [List.count_cons, Nat.cast_add, add_mul, sum_add_distrib, ih, beq_iff_eq,
      Prod.mk.injEq]
    have : ∑ u, ∑ v, (((if a = u ∧ b = v then 1 else 0 : ℕ) : ℤ)) * w u v = w a b := by
      rw [sum_eq_single a, sum_eq_single b] <;> simp +contextual [eq_comm]
    rw [this]
    simp [wt, add_comm]

omit [Fintype V] [DecidableEq V] in
/-- If every vertex with incoming flow has outgoing flow, the support has walks of any length. -/
theorem exists_long {f : V → V → ℤ} (hnext : ∀ u v, 0 < f u v → ∃ q, 0 < f v q) (n : ℕ) {v : V}
    (hv : ∃ q, 0 < f v q) :
    ∃ l y, Walk v l y ∧ l.length = n ∧ ∀ s ∈ l, 0 < f s.1 s.2 := by
  induction n generalizing v with
  | zero => exact ⟨[], v, rfl, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := hv
    obtain ⟨l, y, h1, h2, h3⟩ := ih (hnext v q hq)
    refine ⟨(v, q) :: l, y, ⟨rfl, h1⟩, by simp [h2], ?_⟩
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hq
    · exact h3 s hs

omit [DecidableEq V] in
/-- A nonzero nonnegative circulation has a circuit in its support. -/
theorem exists_circ_supp {f : V → V → ℤ} (h0 : ∀ u v, 0 ≤ f u v)
    (hb : ∀ p, ∑ v, f p v = ∑ u, f u p) {a b : V} (hab : 0 < f a b) :
    ∃ l, IsCirc (fun u v => 0 < f u v) l := by
  have hnext : ∀ u v, 0 < f u v → ∃ q, 0 < f v q := by
    intro u v huv
    by_contra hno
    push Not at hno
    have h1 : ∑ q, f v q ≤ 0 := sum_nonpos fun q _ => hno q
    have h2 : f u v ≤ ∑ u, f u v := single_le_sum (fun u _ => h0 u v) (mem_univ u)
    linarith [hb v]
  obtain ⟨l, y, h1, h2, h3⟩ := exists_long hnext (Fintype.card V + 1) ⟨b, hab⟩
  have hd : ¬ (l.map Prod.fst).Nodup := fun hd => by
    have := hd.length_le_card
    simp [h2] at this
  obtain ⟨c, s, m, s', d, rfl, he⟩ := exists_split hd
  obtain ⟨y1, -, h5⟩ := isWalk_append.1 h1
  obtain ⟨y2, h6, h7⟩ := isWalk_append.1 h5
  have hy : y1 = y2 := by rw [← h6.1, ← h7.1, he]
  subst hy
  obtain ⟨p, m', h8, h9, h10, h11⟩ := exists_simple h6 (by simp)
  exact ⟨m', ⟨p, h8⟩, h10, h9, fun t ht => h3 t (by
    have := h11 t ht
    simp only [List.mem_append]; tauto)⟩

/-- A nonnegative integer circulation is covered by circuits, at most as many as its weight. -/
theorem decomp {Adj : V → V → Prop} {w : V → V → ℤ} (hw : ∀ l, IsCirc Adj l → 1 ≤ wt w l)
    (f : V → V → ℤ) (h0 : ∀ u v, 0 ≤ f u v) (hs : ∀ u v, 0 < f u v → Adj u v)
    (hb : ∀ p, ∑ v, f p v = ∑ u, f u p) :
    ∃ M : List (List (V × V)), (∀ l ∈ M, IsCirc Adj l) ∧
      (M.length : ℤ) ≤ ∑ u, ∑ v, f u v * w u v ∧ ∀ u v, 0 < f u v → ∃ l ∈ M, (u, v) ∈ l := by
  induction hn : (∑ u, ∑ v, f u v).toNat using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hf : ∀ u v, f u v = 0
    · exact ⟨[], by simp, by simp [hf], fun u v h => by simp [hf] at h⟩
    push Not at hf
    obtain ⟨a, b, hab⟩ := hf
    obtain ⟨c, hc⟩ := exists_circ_supp h0 hb (lt_of_le_of_ne (h0 a b) hab.symm)
    obtain ⟨x, hx⟩ := hc.closed
    have hcA : IsCirc Adj c := ⟨hc.closed, hc.ne, hc.nodup, fun s h => hs _ _ (hc.adj s h)⟩
    have hle : ∀ u v, (c.count (u, v) : ℤ) ≤ f u v := fun u v => by
      by_cases hm : (u, v) ∈ c
      · have h1 := List.nodup_iff_count_le_one.1 (List.Nodup.of_map _ hc.nodup) (u, v)
        have h2 : 0 < f u v := hc.adj _ hm
        omega
      · rw [List.count_eq_zero_of_not_mem hm]; exact_mod_cast h0 u v
    have hsum : ∑ u, ∑ v, (c.count (u, v) : ℤ) = c.length := by
      have := sum_count_mul (fun _ _ => (1 : ℤ)) c
      simpa [wt] using this
    have hle' : ∑ u, ∑ v, (c.count (u, v) : ℤ) ≤ ∑ u, ∑ v, f u v :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => hle u v
    have hpos := List.length_pos_iff.2 hc.ne
    obtain ⟨M, h1, h2, h3⟩ := ih (∑ u, ∑ v, (f u v - c.count (u, v))).toNat
      (by simp only [sum_sub_distrib]; omega) (fun u v => f u v - c.count (u, v))
      (fun u v => by linarith [hle u v]) (fun u v h => hs u v (by
        have : (0 : ℤ) ≤ c.count (u, v) := by positivity
        linarith))
      (fun p => by simp only [sum_sub_distrib, hb p, closed_balance hx p]) rfl
    refine ⟨c :: M, ?_, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hcA
      · exact h1 l hl
    · simp only [sub_mul, sum_sub_distrib, sum_count_mul] at h2
      have := hw c hcA
      push_cast [List.length_cons]
      linarith
    · intro u v huv
      by_cases hm : (u, v) ∈ c
      · exact ⟨c, by simp, hm⟩
      · obtain ⟨l, hl, hl'⟩ := h3 u v (by
          rw [List.count_eq_zero_of_not_mem hm]; simpa using huv)
        exact ⟨l, by simp [hl], hl'⟩

end Gallai
