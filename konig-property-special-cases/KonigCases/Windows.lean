/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigCases.Basic

/-!
# Windows

When the incomparability graph is connected, the order is exhausted by a sequence of convex sets
with bounded chains. This treats bounded and unbounded orders together.
-/

@[expose] public section

universe u

open Filter

namespace KonigSpecialCases

variable {P : Type u}

/-- The incomparability graph is connected. -/
def IncConnected (P : Type u) [PartialOrder P] : Prop := ∀ x y : P, Relation.ReflTransGen Inc x y

theorem incConnected_inv [i : PartialOrder P] (h : IncConnected P) : @IncConnected P (inv i) := by
  intro x y
  induction h x y with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ k ih => exact ih.tail ⟨k.2, k.1⟩

/-- The elements below `z` and not below `y` have bounded chains. -/
theorem bddChains_interval [PartialOrder P] (h1 : H1 P) (hc : IncConnected P) (z y : P) :
    BddChains {e | e < z ∧ ¬ e < y} := by
  induction hc z y with
  | refl => exact bddChains_empty.mono fun e he => he.2 he.1
  | @tail w w' _ hw ih =>
    refine (ih.union (h1 w')).mono fun e he => ?_
    by_cases hew : e < w
    · refine Or.inr ⟨fun h => ?_, fun h => ?_⟩
      · rcases h.eq_or_lt with h | h
        · exact hw.2 (h ▸ hew.le)
        · exact he.2 h
      · exact hw.2 (h.trans hew.le)
    · exact Or.inl ⟨he.1, hew⟩

theorem bddChains_interval' [i : PartialOrder P] (h1 : H1 P) (hc : IncConnected P) (z y : P) :
    BddChains {e | z < e ∧ ¬ y < e} :=
  bddChains_of_inv (@bddChains_interval P (inv i) (h1_inv h1) (incConnected_inv hc) z y)

/-- Every element is below almost all terms of an increasing sequence. -/
theorem eventually_lt [PartialOrder P] (h1 : H1 P) (hc : IncConnected P) (d : ℕ → P)
    (hd : StrictMono d)
    (x : P) : ∀ᶠ m in atTop, x < d m := by
  by_cases h : ∃ m, x < d m
  · obtain ⟨m, hm⟩ := h
    exact eventually_atTop.2 ⟨m, fun n hn => hm.trans_le (hd.monotone hn)⟩
  · push Not at h
    exact (not_bddChains_seq (bddChains_interval' h1 hc (d 0) x) (fun n => d (n + 1))
      (fun n => ⟨hd (Nat.succ_pos n), h _⟩) fun n m hnm => hd (by omega)).elim

/-- The upper half of the windows. -/
theorem exists_upper_window [PartialOrder P] (h1 : H1 P) (hc : IncConnected P) (o : P) :
    ∃ U : ℕ → Set P, (∀ m x y, y ≤ x → x ∈ U m → y ∈ U m) ∧ (∀ x, ∀ᶠ m in atTop, x ∈ U m) ∧
      ∀ m, BddChains {e | o < e ∧ e ∈ U m} := by
  by_cases hb : BddChains {e | o < e}
  · exact ⟨fun _ => Set.univ, fun _ _ _ _ _ => trivial,
      fun _ => Eventually.of_forall fun _ => trivial,
      fun _ => hb.mono fun e he => he.1⟩
  · have hno : ∀ x : P, ∃ y, x < y := by
      intro x
      by_contra hx
      push Not at hx
      exact hb ((bddChains_interval' h1 hc o x).mono fun e he => ⟨he, hx e⟩)
    have : NoMaxOrder P := ⟨hno⟩
    have : Nonempty P := ⟨o⟩
    obtain ⟨d, hd⟩ := Nat.exists_strictMono P
    refine ⟨fun m => {e | e ≤ d m}, fun m x y hyx hx => le_trans hyx hx,
      fun x => (eventually_lt h1 hc d hd x).mono fun m hm => hm.le, fun m => ?_⟩
    refine ((bddChains_interval h1 hc (d m) o).union
        (bddChains_singleton (d m))).mono fun e he => ?_
    rcases (show e ≤ d m from he.2).eq_or_lt with h | h
    · exact Or.inr h
    · exact Or.inl ⟨h, fun h' => lt_asymm h' he.1⟩

/-- The windows `W m`: convex sets with bounded chains, such that each element is in almost all. -/
def IsWindow [PartialOrder P] (W : ℕ → Set P) : Prop :=
  (∀ m x y z, x ∈ W m → z ∈ W m → x ≤ y → y ≤ z → y ∈ W m) ∧
  (∀ x, ∀ᶠ m in atTop, x ∈ W m) ∧ ∀ m, BddChains (W m)

theorem isWindow_inv [i : PartialOrder P] {W : ℕ → Set P} (h : IsWindow W) :
    @IsWindow P (inv i) W :=
  ⟨fun m x y z hx hz hxy hyz => h.1 m z y x hz hx hyz hxy, h.2.1, fun m => bddChains_inv (h.2.2 m)⟩

theorem exists_window [i : PartialOrder P] (h1 : H1 P) (hc : IncConnected P) (o : P) :
    ∃ W : ℕ → Set P, IsWindow W := by
  obtain ⟨U, hU, hUe, hUa⟩ := exists_upper_window h1 hc o
  obtain ⟨L, hL, hLe, hLa⟩ := @exists_upper_window P (inv i) (h1_inv h1) (incConnected_inv hc) o
  refine ⟨fun m => U m ∩ L m, fun m x y z hx hz hxy hyz => ⟨hU m z y hyz hz.1, hL m x y hxy hx.2⟩,
    fun x => (hUe x).and (hLe x), fun m => ?_⟩
  have hLa' : BddChains {e | e < o ∧ e ∈ L m} := bddChains_of_inv (hLa m)
  refine (((hUa m).union hLa').union ((h1 o).union (bddChains_singleton o))).mono fun e he => ?_
  by_cases h : e ≤ o
  · rcases h.eq_or_lt with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr ⟨h, he.2⟩)
  · by_cases h' : o ≤ e
    · exact Or.inl (Or.inl ⟨lt_of_le_not_ge h' h, he.1⟩)
    · exact Or.inr (Or.inl ⟨h, h'⟩)

end KonigSpecialCases
