/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoTough.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The toughness of `G(L, u, v, ℓ, m)`

Theorem 4 of the paper.
-/

public section

namespace Toughness.Impl

open SimpleGraph

/-- `x` reaches `y` in `L - S` along at most `n` edges, for `x` outside `S`. -/
def reach (S : Finset (Fin 8)) : ℕ → Fin 8 → Fin 8 → Bool
  | 0, x, y => x == y
  | n + 1, x, y => x == y ||
      (List.finRange 8).any fun z => adjL x z && !decide (z ∈ S) && reach S n z y

/-- The least vertex of each component of `L - S` that contains neither `u` nor `v`. -/
def reps (S : Finset (Fin 8)) : Finset (Fin 8) :=
  Finset.univ.filter fun x => x ∉ S ∧
    ∀ y, y ∉ S → (term y = true ∨ y < x) → reach S 4 x y = false

/-- Check over the 256 subsets of `L`. Let `ω` be the number of representatives. Then `2ω ≤ |S|`,
`ω ≤ 2`, and every vertex of `L - S` reaches `u`, `v` or a representative. -/
theorem local_check : ∀ S : Finset (Fin 8), 2 * (reps S).card ≤ S.card ∧ (reps S).card ≤ 2 ∧
    ∀ x, x ∉ S → ∃ y, y ∉ S ∧ reach S 4 x y = true ∧ (term y = true ∨ y ∈ reps S) := by
  decide +kernel

variable {l m : ℕ}

/-- The part of `S` in the copy `i`. -/
def trace (S : Finset (Vert l m)) (i : Fin m) : Finset (Fin 8) :=
  Finset.univ.filter fun x => .inr (i, x) ∈ S

theorem mem_trace {S : Finset (Vert l m)} {i : Fin m} {x : Fin 8} :
    x ∈ trace S i ↔ Sum.inr (i, x) ∈ S := by simp [trace]

/-- `G - S`. -/
abbrev del (S : Finset (Vert l m)) : SimpleGraph ↥((↑S : Set (Vert l m))ᶜ) :=
  (bbv l m).induce (↑S : Set (Vert l m))ᶜ

theorem reach_sound (S : Finset (Vert l m)) (i : Fin m) (n : ℕ) : ∀ (x y : Fin 8)
    (hx : Sum.inr (i, x) ∉ S) (hy : Sum.inr (i, y) ∉ S), reach (trace S i) n x y = true →
    (del S).Reachable ⟨.inr (i, x), by simpa using hx⟩ ⟨.inr (i, y), by simpa using hy⟩ := by
  induction n with
  | zero =>
    intro x y hx hy h
    obtain rfl : x = y := by simpa [reach] using h
    exact .refl _
  | succ n ih =>
    intro x y hx hy h
    simp only [reach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, mem_trace] at h
    rcases h with rfl | ⟨z, -, ⟨hxz, hz⟩, hr⟩
    · exact .refl _
    · refine Reachable.trans (Adj.reachable ?_) (ih z y hz hy hr)
      change adjG (l := l) (.inr (i, x)) (.inr (i, z))
      exact .inl ⟨rfl, hxz⟩

/-- If `S` contains `T`, then `c(G - S) ≤ 1 + Σ ωᵢ`. -/
theorem card_comp_le (S : Finset (Vert l m)) (hne : Nonempty (del S).ConnectedComponent)
    (hS : ∀ k, Sum.inl k ∈ S) :
    Nat.card (del S).ConnectedComponent ≤ 1 + ∑ i, (reps (trace S i)).card := by
  classical
  let T := Option (Σ i : Fin m, {x // x ∈ reps (trace S i)})
  have hT : Nat.card T = 1 + ∑ i, (reps (trace S i)).card := by
    simp [T, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma, add_comm]
  let isT : ↥((↑S : Set (Vert l m))ᶜ) → Prop := fun w => ∃ i x, w.1 = .inr (i, x) ∧ term x = true
  let f : T → (del S).ConnectedComponent := fun t => match t with
    | none => if h : ∃ w, isT w then (del S).connectedComponentMk h.choose else hne.some
    | some ⟨i, x⟩ => (del S).connectedComponentMk ⟨.inr (i, x.1), by
        have := x.2
        simp only [reps, Finset.mem_filter, mem_trace] at this
        simpa using this.2.1⟩
  rw [← hT]
  refine Nat.card_le_card_of_surjective f ?_
  intro c
  induction c using ConnectedComponent.ind with | _ v
  obtain ⟨k | ⟨i, x⟩, hv⟩ := v
  · exact absurd (hS k) (by simpa using hv)
  have hx : Sum.inr (i, x) ∉ S := by simpa using hv
  obtain ⟨y, hy, hr, hy'⟩ := (local_check (trace S i)).2.2 x (by rwa [mem_trace])
  rw [mem_trace] at hy
  have hreach := reach_sound S i 4 x y hx hy hr
  rcases hy' with ht | hrep
  · refine ⟨none, ?_⟩
    have hex : ∃ w, isT w := ⟨⟨.inr (i, y), by simpa using hy⟩, i, y, rfl, ht⟩
    simp only [f, dite_eq_left hex]
    refine ConnectedComponent.sound (Reachable.trans ?_ hreach.symm)
    obtain ⟨j, z, hz, htz⟩ := hex.choose_spec
    by_cases he : hex.choose = ⟨.inr (i, y), by simpa using hy⟩
    · rw [he]
    · refine Adj.reachable ?_
      change adjG hex.choose.1 (.inr (i, y))
      have he' : hex.choose.1 ≠ .inr (i, y) := fun h => he (Subtype.ext h)
      rw [hz] at he' ⊢
      exact .inr ⟨fun h => he' (congrArg _ h), htz, ht⟩
  · exact ⟨some ⟨i, y, hrep⟩, ConnectedComponent.sound hreach.symm⟩

theorem card_eq (S : Finset (Vert l m)) (hS : ∀ k, Sum.inl k ∈ S) :
    S.card = l + ∑ i, (trace S i).card := by
  have : S.card = ∑ v : Vert l m, if v ∈ S then 1 else 0 := by simp
  rw [this, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hS, ite_true, trace, Finset.card_filter]
  simp

/-- If `G - S` is disconnected, then `S` contains `T`. -/
theorem universal_of_components (S : Finset (Vert l m))
    (h : 1 < Nat.card (del S).ConnectedComponent) (k : Fin l) : Sum.inl k ∈ S := by
  by_contra hk
  have : Subsingleton (del S).ConnectedComponent := by
    have key : ∀ v, (del S).Reachable v ⟨.inl k, by simpa using hk⟩ := by
      intro v
      by_cases hv : v = ⟨.inl k, by simpa using hk⟩
      · rw [hv]
      · refine Adj.reachable ?_
        obtain ⟨j | q, hj⟩ := v
        · exact fun e => hv (by subst e; rfl)
        · trivial
    refine ⟨fun a b => ?_⟩
    induction a using ConnectedComponent.ind with | _ a
    induction b using ConnectedComponent.ind with | _ b
    exact ConnectedComponent.sound ((key a).trans (key b).symm)
  have := Nat.card_of_subsingleton ((del S).connectedComponentMk ⟨.inl k, by simpa using hk⟩)
  omega

/-- Theorem 4, lower bound. -/
theorem bbv_tough (hl : 2 ≤ l) : IsTough (bbv l m) ((l + 4 * m) / (2 * m + 1)) := by
  intro S hc
  change 1 < Nat.card (del S).ConnectedComponent at hc
  change _ * (Nat.card (del S).ConnectedComponent : ℝ) ≤ _
  have hS := universal_of_components S hc
  have hne : Nonempty (del S).ConnectedComponent := (Nat.card_pos_iff.1 (lt_trans Nat.zero_lt_one hc)).1
  have h1 := card_comp_le S hne hS
  have h2 := card_eq S hS
  have h3 : 2 * ∑ i, (reps (trace S i)).card ≤ ∑ i, (trace S i).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (local_check (trace S i)).1
  have h4 : ∑ i, (reps (trace S i)).card ≤ 2 * m := by
    calc _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ => (local_check (trace S i)).2.1
      _ = 2 * m := by simp [mul_comm]
  generalize ∑ i, (reps (trace S i)).card = W at *
  have h5 : (l : ℝ) + 2 * W ≤ S.card := by
    have : l + 2 * W ≤ S.card := by omega
    exact_mod_cast this
  have h6 : (Nat.card (del S).ConnectedComponent : ℝ) ≤ 1 + W := by exact_mod_cast h1
  have h7 : (W : ℝ) ≤ 2 * m := by exact_mod_cast h4
  have h8 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hm : (0 : ℝ) < 2 * m + 1 := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left h6 (by positivity)) (le_trans ?_ h5)
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  nlinarith [mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 h7)]

theorem isTough_mono {V : Type*} {G : SimpleGraph V} {s t : ℝ} (h : IsTough G t) (hst : s ≤ t) :
    IsTough G s := fun S hS =>
  (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _)).trans (h S hS)

/-- The extremal set `U`: the vertices of `T` and the vertices of degree 4 in each copy of `L`. -/
def cut (l m : ℕ) : Finset (Vert l m) :=
  Finset.univ.filter fun v => Sum.elim (fun _ => true) (fun c => decide (4 ≤ c.2)) v = true

/-- The component of `G - U`: the clique, or one of the two isolated vertices of a copy. -/
def label : Vert l m → Option (Fin m × Bool)
  | .inl _ => none
  | .inr (i, x) => if x = 1 then some (i, false) else if x = 3 then some (i, true) else none

theorem label_adj : ∀ v w : Vert l m, v ∉ cut l m → w ∉ cut l m → (bbv l m).Adj v w →
    label v = label w := by
  rintro (k | ⟨i, x⟩) (k' | ⟨j, y⟩) hv hw h
  · simp [cut] at hv
  · simp [cut] at hv
  · simp [cut] at hw
  · have hx : ¬ 4 ≤ x := by simpa [cut] using hv
    have hy : ¬ 4 ≤ y := by simpa [cut] using hw
    have h1 : ∀ x y : Fin 8, ¬ 4 ≤ x → ¬ 4 ≤ y → adjL x y = false := by decide
    have h2 : ∀ x : Fin 8, term x = true → x ≠ 1 ∧ x ≠ 3 := by decide
    rcases h with ⟨_, h⟩ | ⟨_, h, h'⟩
    · simp [h1 x y hx hy] at h
    · simp [label, h2 x h, h2 y h']

theorem card_cut (l m : ℕ) : (cut l m).card = l + 4 * m := by
  have h : ∀ i, trace (cut l m) i = Finset.univ.filter fun x : Fin 8 => 4 ≤ x := by
    intro i; ext x; simp [trace, cut]
  have h4 : (Finset.univ.filter fun x : Fin 8 => 4 ≤ x).card = 4 := by decide
  rw [card_eq _ (by simp [cut])]
  simp [h, h4, mul_comm]

theorem card_comp_cut (hm : 1 ≤ m) : 2 * m + 1 ≤ Nat.card (del (cut l m)).ConnectedComponent := by
  have hw : ∀ (v w : ↥((↑(cut l m) : Set (Vert l m))ᶜ)) (_ : (del (cut l m)).Walk v w),
      label v.1 = label w.1 := by
    intro v w p
    induction p with
    | nil => rfl
    | @cons a b c h _ ih =>
      exact (label_adj a.1 b.1 (fun e => a.2 e) (fun e => b.2 e) h).trans ih
  let f : (del (cut l m)).ConnectedComponent → Option (Fin m × Bool) :=
    ConnectedComponent.lift (fun v => label v.1) fun v w p _ => hw v w p
  have hf : Function.Surjective f := by
    rintro (_ | ⟨i, b⟩)
    · exact ⟨connectedComponentMk _ ⟨.inr (⟨0, hm⟩, 0), by simp [cut]⟩, rfl⟩
    · cases b
      · exact ⟨connectedComponentMk _ ⟨.inr (i, 1), by simp [cut]⟩, rfl⟩
      · exact ⟨connectedComponentMk _ ⟨.inr (i, 3), by simp [cut]⟩, rfl⟩
  have := Nat.card_le_card_of_surjective f hf
  simpa [Nat.card_eq_fintype_card, Fintype.card_option, mul_comm] using this

/-- Theorem 4: the toughness of `G(L, u, v, ℓ, m)` is `(ℓ + 4m) / (2m + 1)`. -/
theorem bbv_tough_iff (hl : 2 ≤ l) (hm : 1 ≤ m) (t : ℝ) :
    IsTough (bbv l m) t ↔ t ≤ (l + 4 * m) / (2 * m + 1) := by
  refine ⟨fun h => ?_, fun h => isTough_mono (bbv_tough hl) h⟩
  have hc := card_comp_cut (l := l) hm
  have h1 := h (cut l m) (lt_of_lt_of_le (by omega) hc)
  change t * (Nat.card (del (cut l m)).ConnectedComponent : ℝ) ≤ _ at h1
  rw [card_cut] at h1
  push_cast at h1
  rw [le_div_iff₀ (by positivity)]
  have hc' : (2 * m + 1 : ℝ) ≤ Nat.card (del (cut l m)).ConnectedComponent := by exact_mod_cast hc
  rcases le_total 0 t with ht | ht
  · exact (mul_le_mul_of_nonneg_left hc' ht).trans h1
  · exact (mul_nonpos_of_nonpos_of_nonneg ht (by positivity)).trans (by positivity)

end Toughness.Impl
