/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Data.Finset.Max

/-!
# Transfinite extension in an incidence structure

`R l` is the set of points of the line `l`. Two distinct lines have at most one common point, there
are at most `c` lines and each has at least `c` points, for an infinite cardinal `c`.

There is one task for each line `l` and each element of a type of cardinal `κ l`. The tasks are
well-ordered so that every initial segment has fewer than `c` elements, and each task adds at most
one point. The bounds are proved for the final set, without an invariant along the recursion.
-/

@[expose] public section

open Cardinal Set

universe u

namespace TwoPointSets.Proofs

variable {P Λ : Type u}

/-- `p` is a new point of `l`, and every other line through `p` has at most one point of `S`. -/
def IsGood (R : Λ → Set P) (S : Set P) (l : Λ) (p : P) : Prop :=
  p ∈ R l ∧ p ∉ S ∧ ∀ m, m ≠ l → p ∈ R m → (R m ∩ S).Subsingleton

/-- A line with at least `c` points has a good point relative to a set of fewer than `c` points. -/
theorem exists_isGood {R : Λ → Set P} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hR : ∀ l m, l ≠ m → (R l ∩ R m).Subsingleton) {S : Set P} (hS : #S < c) {l : Λ}
    (hl : c ≤ #(R l)) : ∃ p, IsGood R S l p := by
  by_contra H
  have key : ∀ p : ↥(R l \ S), ∃ q : S × S, ∃ m, m ≠ l ∧ (p : P) ∈ R m ∧
      (q.1 : P) ∈ R m ∧ (q.2 : P) ∈ R m ∧ (q.1 : P) ≠ q.2 := by
    rintro ⟨p, hp, hpS⟩
    by_contra h
    refine H ⟨p, hp, hpS, fun m hm hpm a ha b hb => ?_⟩
    by_contra hab
    exact h ⟨(⟨a, ha.2⟩, ⟨b, hb.2⟩), m, hm, hpm, ha.1, hb.1, hab⟩
  choose f m hml hpm h1 h2 hne using key
  have inj : Function.Injective f := by
    intro p q hpq
    have hm : m p = m q := by
      by_contra hm
      refine hne p (hR _ _ hm ⟨h1 p, ?_⟩ ⟨h2 p, ?_⟩)
      · rw [hpq]; exact h1 q
      · rw [hpq]; exact h2 q
    refine Subtype.ext (hR _ _ (hml p) ⟨hpm p, p.2.1⟩ ⟨?_, q.2.1⟩)
    rw [hm]; exact hpm q
  have b1 : #↥(R l \ S) ≤ #S * #S := by
    simpa using mk_le_of_injective inj
  have b2 : #(R l) ≤ #S + #S * #S :=
    calc #(R l) ≤ #↥(S ∪ (R l \ S)) := mk_le_mk_of_subset (by simp)
      _ ≤ #S + #↥(R l \ S) := mk_union_le _ _
      _ ≤ _ := by gcongr
  exact absurd (hl.trans b2) (not_le.2 (add_lt_of_lt hc hS (mul_lt_of_lt hc hS hS)))

/-- The points available before stage `t`. -/
def Earlier {T : Type u} [LT T] (A : Set P) (p : T → Option P) (t : T) : Set P :=
  A ∪ {x | ∃ s < t, p s = some x}

section Recursion

variable {T : Type u} [LinearOrder T] [WellFoundedLT T]

/-- Recursion: each stage adds a good point while its line has too few points. -/
theorem exists_recursion (R : Λ → Set P) (κ : Λ → Cardinal.{u}) (A : Set P) (L : T → Λ) :
    ∃ p : T → Option P,
      (∀ t x, p t = some x →
        #↥(R (L t) ∩ Earlier A p t) < κ (L t) ∧ IsGood R (Earlier A p t) (L t) x) ∧
      (∀ t, #↥(R (L t) ∩ Earlier A p t) < κ (L t) → (∃ x, IsGood R (Earlier A p t) (L t) x) →
        ∃ x, p t = some x) := by
  classical
  let step : Set P → T → Option P := fun S t =>
    if h : ∃ x, #↥(R (L t) ∩ S) < κ (L t) ∧ IsGood R S (L t) x then some h.choose else none
  let p : T → Option P := (wellFounded_lt (α := T)).fix fun t ih =>
    step (A ∪ {x | ∃ s, ∃ h : s < t, ih s h = some x}) t
  have hp : ∀ t, p t = step (Earlier A p t) t := by
    intro t
    have := (wellFounded_lt (α := T)).fix_eq (fun t (ih : ∀ s, s < t → Option P) =>
      step (A ∪ {x | ∃ s, ∃ h : s < t, ih s h = some x}) t) t
    refine this.trans ?_
    simp only [Earlier, exists_prop]
    rfl
  refine ⟨p, fun t x hx => ?_, fun t h1 h2 => ?_⟩
  · rw [hp t] at hx
    by_cases h : ∃ x, #↥(R (L t) ∩ Earlier A p t) < κ (L t) ∧ IsGood R (Earlier A p t) (L t) x
    · simp only [step, dite_eq_left h, Option.some.injEq] at hx
      exact hx ▸ h.choose_spec
    · simp only [step, dite_eq_right h, reduceCtorEq] at hx
  · obtain ⟨x, hx⟩ := h2
    have h : ∃ x, #↥(R (L t) ∩ Earlier A p t) < κ (L t) ∧ IsGood R (Earlier A p t) (L t) x :=
      ⟨x, h1, hx⟩
    exact ⟨h.choose, by rw [hp t]; simp only [step, dite_eq_left h]⟩

omit [WellFoundedLT T] in
/-- In a finite set of points of the construction, the last one to enter found all the others. -/
theorem exists_last {A : Set P} {p : T → Option P} {F : Finset P}
    (hF : ∀ x ∈ F, x ∈ A ∨ ∃ t, p t = some x) (hFA : ∃ x ∈ F, x ∉ A) :
    ∃ x ∈ F, ∃ t, p t = some x ∧ ∀ y ∈ F, y ≠ x → y ∈ Earlier A p t := by
  classical
  have h : ∀ x : P, ∃ t : T, x ∈ F → x ∉ A → p t = some x := by
    obtain ⟨x₀, h0, h0A⟩ := hFA
    obtain ⟨t₀, -⟩ := (hF x₀ h0).resolve_left h0A
    intro x
    by_cases hx : x ∈ F ∧ x ∉ A
    · obtain ⟨t, ht⟩ := (hF x hx.1).resolve_left hx.2
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨t₀, fun a b => absurd ⟨a, b⟩ hx⟩
  choose τ hτ using h
  obtain ⟨x₀, h0, h0A⟩ := hFA
  obtain ⟨x, hx, hmax⟩ := (F.filter (· ∉ A)).exists_max_image τ ⟨x₀, by simp [h0, h0A]⟩
  rw [Finset.mem_filter] at hx
  refine ⟨x, hx.1, τ x, hτ x hx.1 hx.2, fun y hy hyx => ?_⟩
  by_cases hyA : y ∈ A
  · exact Or.inl hyA
  · have hpy := hτ y hy hyA
    refine Or.inr ⟨τ y, lt_of_le_of_ne (hmax y (by simp [hy, hyA])) fun e => hyx ?_, hpy⟩
    rw [e, hτ x hx.1 hx.2] at hpy
    exact (Option.some.inj hpy).symm

end Recursion

/-- **Extension with prescribed cardinals**, abstract form. -/
theorem extension_incidence (R : Λ → Set P) {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hΛ : #Λ ≤ c)
    (hRc : ∀ l, c ≤ #(R l)) (hR : ∀ l m, l ≠ m → (R l ∩ R m).Subsingleton)
    (κ : Λ → Cardinal.{u}) (hκ2 : ∀ l, 2 ≤ κ l) (hκc : ∀ l, κ l ≤ c)
    (A : Set P) (hA : #A < c) (hAκ : ∀ l, #↥(R l ∩ A) ≤ κ l) :
    ∃ M : Set P, A ⊆ M ∧ ∀ l, #↥(R l ∩ M) = κ l := by
  classical
  let T : Type u := Σ l, (κ l).out
  have hT : #T ≤ c := by
    calc #T = Cardinal.sum κ := by simp [T, mk_sigma]
      _ ≤ Cardinal.sum fun _ : Λ => c := sum_le_sum _ _ hκc
      _ = #Λ * c := by simp
      _ ≤ c * c := by gcongr
      _ = c := mul_eq_self hc
  obtain ⟨_, _, hr⟩ := exists_ord_eq_type_lt T
  have hIio : ∀ t : T, #(Iio t) < c := fun t => (mk_Iio_lt t hr).trans_le hT
  obtain ⟨p, hp1, hp2⟩ := exists_recursion R κ A (fun t : T => t.1)
  have hprev : ∀ t, #(Earlier A p t) < c := by
    intro t
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hc hA (lt_of_le_of_lt ?_ (hIio t)))
    have : ∀ x : {x | ∃ s < t, p s = some x}, ∃ s : Iio t, p s = some (x : P) :=
      fun ⟨x, s, hs, h⟩ => ⟨⟨s, hs⟩, h⟩
    choose g hg using this
    refine mk_le_of_injective (f := g) fun x y h => Subtype.ext (Option.some.inj ?_)
    rw [← hg x, ← hg y, h]
  have hp3 : ∀ t, #↥(R t.1 ∩ Earlier A p t) < κ t.1 → ∃ x, p t = some x :=
    fun t h => hp2 t h (exists_isGood hc hR (hprev t) (hRc _))
  have hinj : ∀ s t x, p s = some x → p t = some x → s = t := by
    have aux : ∀ s t x, p s = some x → p t = some x → ¬ s < t := fun s t x hs ht hst =>
      (hp1 t x ht).2.2.1 (Or.inr ⟨s, hst, hs⟩)
    intro s t x hs ht
    exact le_antisymm (not_lt.1 (aux t s x ht hs)) (not_lt.1 (aux s t x hs ht))
  let M : Set P := A ∪ {x | ∃ t, p t = some x}
  have hPM : ∀ t, Earlier A p t ⊆ M := by
    rintro t x (hx | ⟨s, -, hs⟩)
    exacts [Or.inl hx, Or.inr ⟨s, hs⟩]
  refine ⟨M, subset_union_left, fun l => le_antisymm ?_ ?_⟩
  · rcases lt_or_ge (κ l) ℵ₀ with hfin | hinf
    · obtain ⟨n, hn⟩ := lt_aleph0.1 hfin
      by_contra hlt
      rw [hn, not_le] at hlt
      have h1 : ((n + 1 : ℕ) : Cardinal) ≤ #↥(R l ∩ M) := by
        rw [Nat.cast_succ]; rw [← succ_natCast]; exact Order.succ_le_of_lt hlt
      obtain ⟨F', hF', hFc⟩ := le_mk_iff_exists_subset.1 h1
      obtain ⟨F, rfl, hcard⟩ := mk_set_eq_nat_iff_finset.1 hFc
      have hFA : ∃ x ∈ F, x ∉ A := by
        by_contra h
        push Not at h
        have : #(F : Set P) ≤ κ l :=
          (mk_le_mk_of_subset (t := R l ∩ A) fun x hx => ⟨(hF' hx).1, h x hx⟩).trans (hAκ l)
        rw [hFc, hn, Nat.cast_le] at this
        omega
      obtain ⟨x, hx, t, ht, hprevx⟩ := exists_last (A := A) (p := p)
        (fun x hx => (hF' hx).2) hFA
      have hsub : ((F.erase x : Finset P) : Set P) ⊆ R l ∩ Earlier A p t := fun y hy => by
        rw [Finset.mem_coe, Finset.mem_erase] at hy
        exact ⟨(hF' hy.2).1, hprevx y hy.2 hy.1⟩
      have hle : (n : Cardinal) ≤ #↥(R l ∩ Earlier A p t) := by
        have e : #((F.erase x : Finset P) : Set P) = ((F.erase x).card : Cardinal) := mk_coe_finset
        have := mk_le_mk_of_subset hsub
        rwa [e, Finset.card_erase_of_mem hx, hcard, Nat.add_sub_cancel] at this
      by_cases hl : t.1 = l
      · have := (hp1 t x ht).1
        rw [hl, hn] at this
        exact absurd hle (not_le.2 this)
      · have hs := (hp1 t x ht).2.2.2 l (Ne.symm hl) (hF' hx).1
        have h2 := hκ2 l
        rw [hn] at h2
        exact absurd (h2.trans (hle.trans (mk_le_one_iff_set_subsingleton.2 hs)))
          (not_le.2 one_lt_two)
    · let X : Set P := {x | x ∈ R l ∧ ∃ t, t.1 ≠ l ∧ p t = some x}
      have hX : X.Finite := by
        by_contra hX
        obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hX 3
        have hFA : ∃ x ∈ F, x ∉ A := by
          obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
          obtain ⟨-, t, -, ht⟩ := hF hx
          exact ⟨x, hx, fun h => (hp1 t x ht).2.2.1 (Or.inl h)⟩
        obtain ⟨x, hx, t, ht, hprevx⟩ := exists_last (A := A) (p := p)
          (fun x hx => Or.inr (let ⟨t, _, h⟩ := (hF hx).2; ⟨t, h⟩)) hFA
        obtain ⟨hxl, t', ht', hpt'⟩ := hF hx
        obtain rfl := hinj _ _ _ ht hpt'
        have hs := (hp1 t x ht).2.2.2 l (Ne.symm ht') hxl
        have : (F.erase x).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
          rw [Finset.mem_erase] at ha hb
          exact hs ⟨(hF ha.2).1, hprevx a ha.2 ha.1⟩ ⟨(hF hb.2).1, hprevx b hb.2 hb.1⟩
        rw [Finset.card_erase_of_mem hx, hcard] at this
        omega
      let Y : Set P := {x | ∃ i : (κ l).out, p ⟨l, i⟩ = some x}
      have hY : #Y ≤ κ l := by
        have : ∀ x : Y, ∃ i : (κ l).out, p ⟨l, i⟩ = some (x : P) := fun x => x.2
        choose g hg using this
        have := mk_le_of_injective (f := g) fun x y h => Subtype.ext (Option.some.inj (by
          rw [← hg x, ← hg y, h]))
        rwa [mk_out] at this
      have hsub : R l ∩ M ⊆ (R l ∩ A) ∪ (Y ∪ X) := by
        rintro x ⟨hxl, hx | ⟨⟨m, i⟩, ht⟩⟩
        · exact Or.inl ⟨hxl, hx⟩
        · by_cases hm : m = l
          · subst hm; exact Or.inr (Or.inl ⟨i, ht⟩)
          · exact Or.inr (Or.inr ⟨hxl, ⟨m, i⟩, hm, ht⟩)
      calc #↥(R l ∩ M) ≤ #↥((R l ∩ A) ∪ (Y ∪ X)) := mk_le_mk_of_subset hsub
        _ ≤ #↥(R l ∩ A) + (#Y + #X) :=
          (mk_union_le _ _).trans (by gcongr; exact mk_union_le _ _)
        _ ≤ κ l + (κ l + κ l) := by
          gcongr
          · exact hAκ l
          · exact (hX.mk_lt_aleph0.le).trans hinf
        _ = κ l := by rw [add_eq_self hinf, add_eq_self hinf]
  · by_contra hlt
    rw [not_le] at hlt
    have : ∀ i : (κ l).out, ∃ x, p ⟨l, i⟩ = some x := fun i =>
      hp3 ⟨l, i⟩ ((mk_le_mk_of_subset (inter_subset_inter_right _ (hPM _))).trans_lt hlt)
    choose g hg using this
    have hle : #(κ l).out ≤ #↥(R l ∩ M) := by
      refine mk_le_of_injective
        (f := fun i => (⟨g i, (hp1 _ _ (hg i)).2.1, Or.inr ⟨_, hg i⟩⟩ : ↥(R l ∩ M))) ?_
      intro i j hij
      have h : g i = g j := congrArg Subtype.val hij
      have := hinj _ _ _ (hg i) (h ▸ hg j)
      exact eq_of_heq (Sigma.mk.inj this).2
    rw [mk_out] at hle
    exact absurd hle (not_le.2 hlt)

end TwoPointSets.Proofs
