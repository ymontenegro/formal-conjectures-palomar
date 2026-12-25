/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A finite-to-one choice from almost disjoint blocks

If two distinct blocks share at most one element, every block has at least `n + 2` elements, and
there are at most `ℵ_n` elements, then one can choose an element of each block so that no element
is chosen infinitely often.
-/

@[expose] public section

open Cardinal Set

universe u

namespace Clouds.Proofs

variable {P L : Type u}

/-- One step of the closure: add every block with two elements in `S`. -/
def step (e : P → Finset L) (S : Set L) : Set L :=
  S ∪ ⋃ x : {x : P // ∃ p ∈ e x, ∃ q ∈ e x, p ≠ q ∧ p ∈ S ∧ q ∈ S}, (e x.1 : Set L)

/-- The least set that contains `S` and every block with two elements in it. -/
def blockClosure (e : P → Finset L) (S : Set L) : Set L := ⋃ k : ℕ, (step e)^[k] S

lemma subset_step (e : P → Finset L) (S : Set L) : S ⊆ step e S := subset_union_left

lemma step_mono (e : P → Finset L) : Monotone (step e) := by
  intro S T h l hl
  rcases hl with hl | hl
  · exact Or.inl (h hl)
  · obtain ⟨⟨x, p, hp, q, hq, hpq, h1, h2⟩, hx⟩ := mem_iUnion.1 hl
    exact Or.inr (mem_iUnion.2 ⟨⟨x, p, hp, q, hq, hpq, h h1, h h2⟩, hx⟩)

lemma iter_mono_idx (e : P → Finset L) (S : Set L) : Monotone fun k : ℕ => (step e)^[k] S := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  exact subset_step e _

lemma subset_blockClosure (e : P → Finset L) (S : Set L) : S ⊆ blockClosure e S :=
  subset_iUnion (fun k : ℕ => (step e)^[k] S) 0

lemma blockClosure_mono (e : P → Finset L) : Monotone (blockClosure e) := fun _ _ h =>
  iUnion_mono fun k => (step_mono e).iterate k h

lemma blockClosure_closed (e : P → Finset L) (S : Set L) {x : P} {p q : L} (hp : p ∈ e x)
    (hq : q ∈ e x) (hpq : p ≠ q) (h1 : p ∈ blockClosure e S) (h2 : q ∈ blockClosure e S) :
    (e x : Set L) ⊆ blockClosure e S := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  obtain ⟨j, hj⟩ := mem_iUnion.1 h2
  intro l hl
  refine mem_iUnion.2 ⟨max i j + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inr (mem_iUnion.2 ⟨⟨x, p, hp, q, hq, hpq, iter_mono_idx e S (le_max_left i j) hi,
    iter_mono_idx e S (le_max_right i j) hj⟩, hl⟩)

lemma mk_step_le (e : P → Finset L)
    (he : ∀ x y, x ≠ y → ∀ p ∈ e x, ∀ q ∈ e x, p ∈ e y → q ∈ e y → p = q)
    {S : Set L} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hS : #S ≤ c) : #(step e S) ≤ c := by
  refine (mk_union_le _ _).trans (add_le_of_le hc hS ?_)
  refine (mk_iUnion_le_sum_mk).trans ?_
  refine (sum_le_sum _ (fun _ => c) fun x => ?_).trans ?_
  · exact (mk_lt_aleph0_iff.2 (e x.1).finite_toSet).le.trans hc
  · rw [sum_const', ← mul_eq_self hc]
    refine mul_le_mul' ?_ (mul_eq_self hc).le
    rw [← mul_eq_self hc]
    refine le_trans ?_ (mul_le_mul' hS hS)
    rw [mul_def]
    choose p hp q hq hpq h1 h2 using
      fun x : {x : P // ∃ p ∈ e x, ∃ q ∈ e x, p ≠ q ∧ p ∈ S ∧ q ∈ S} => x.2
    refine mk_le_of_injective (f := fun x => ((⟨p x, h1 x⟩ : S), (⟨q x, h2 x⟩ : S))) ?_
    intro x y hxy
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
    by_contra hne
    exact hpq x (he x.1 y.1 (fun h => hne (Subtype.ext h)) _ (hp x) _ (hq x)
      (hxy.1 ▸ hp y) (hxy.2 ▸ hq y))

lemma mk_blockClosure_le (e : P → Finset L)
    (he : ∀ x y, x ≠ y → ∀ p ∈ e x, ∀ q ∈ e x, p ∈ e y → q ∈ e y → p = q)
    {S : Set L} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hS : #S ≤ c) : #(blockClosure e S) ≤ c := by
  have h : ∀ k : ℕ, #((step e)^[k] S : Set L) ≤ c := by
    intro k
    induction k with
    | zero => exact hS
    | succ k ih => rw [Function.iterate_succ_apply']; exact mk_step_le e he hc ih
  have h2 : blockClosure e S = ⋃ k : ULift.{u} ℕ, (step e)^[k.down] S := by
    ext l; simp [blockClosure]
  rw [h2]
  refine (mk_iUnion_le_sum_mk).trans ((sum_le_sum _ (fun _ => c) fun k : ULift.{u} ℕ => h k.down).trans ?_)
  rw [sum_const', ← mul_eq_self hc]
  exact mul_le_mul' (by simpa using hc) (mul_eq_self hc).le

/-- A choice of one element from each block that uses no element infinitely often. -/
theorem exists_finite_to_one_choice (n : ℕ) : ∀ {P L : Type u} (e : P → Finset L),
    (∀ x, n + 2 ≤ (e x).card) →
    (∀ x y, x ≠ y → ∀ p ∈ e x, ∀ q ∈ e x, p ∈ e y → q ∈ e y → p = q) →
    #L ≤ ℵ_ n → ∃ g : P → L, (∀ x, g x ∈ e x) ∧ ∀ l, {x | g x = l}.Finite := by
  induction n with
  | zero =>
    intro P L e hcard he hL
    have hL' : #L ≤ ℵ₀ := by simpa using hL
    have : Countable L := mk_le_aleph0_iff.1 hL'
    obtain ⟨f, hf⟩ := exists_injective_nat L
    have h1 : ∀ x, ∃ l ∈ e x, ∃ m ∈ e x, f m < f l := by
      intro x
      have hx := hcard x
      obtain ⟨l, hl, hmax⟩ := (e x).exists_max_image f (Finset.card_pos.1 (by omega))
      obtain ⟨m, hm, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (e x).card) l
      exact ⟨l, hl, m, hm, lt_of_le_of_ne (hmax m hm) fun h => hne (hf h)⟩
    choose g hg m hm hlt using h1
    refine ⟨g, hg, fun l => ?_⟩
    refine Set.Finite.of_finite_image (f := fun x => f (m x))
      ((Set.finite_Iio (f l)).subset ?_) ?_
    · rintro _ ⟨x, rfl, rfl⟩
      exact hlt x
    · intro x hx y hy hxy
      by_contra hne
      have hm' : m x = m y := hf hxy
      have hg' : g x = g y := Eq.trans hx (Eq.symm hy)
      have := he x y hne _ (hg x) _ (hm x) (hg' ▸ hg y) (hm' ▸ hm y)
      exact absurd (hlt x) (by rw [this]; exact lt_irrefl _)
  | succ n ih =>
    intro P L e hcard he hL
    have hc : ℵ₀ ≤ ℵ_ (n : Ordinal.{u}) := aleph0_le_aleph _
    let O := (ℵ_ ((n + 1 : ℕ) : Ordinal.{u})).ord.ToType
    obtain ⟨f, hf⟩ : ∃ f : L → O, Function.Injective f := by
      have : #L ≤ #O := by simpa [O] using hL
      exact ⟨_, (Cardinal.le_def _ _ |>.1 this).some.injective⟩
    let M : O → Set L := fun a => blockClosure e {l | f l ≤ a}
    have hMmono : Monotone M := fun a b hab => blockClosure_mono e fun l hl => le_trans hl hab
    have hseg : ∀ a : O, #(Set.Iic a) ≤ ℵ_ (n : Ordinal.{u}) := by
      intro a
      have h : #(Set.Iic a) < ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) := by
        have := mk_Iic_lt a (by simp [O]) (by simp [O])
        simpa [O] using this
      refine Order.lt_succ_iff.1 (h.trans_eq ?_)
      rw [succ_aleph, Nat.cast_succ]
    have hMcard : ∀ a, #(M a) ≤ ℵ_ (n : Ordinal.{u}) := by
      intro a
      refine mk_blockClosure_le e he hc (le_trans ?_ (hseg a))
      exact mk_le_of_injective (f := fun l : {l | f l ≤ a} => (⟨f l.1, l.2⟩ : Set.Iic a))
        fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
    let two : P → O → Prop := fun x a => ∃ p ∈ e x, ∃ q ∈ e x, p ≠ q ∧ p ∈ M a ∧ q ∈ M a
    have hex : ∀ x, ∃ a, two x a ∧ ∀ b < a, ¬ two x b := by
      intro x
      have hx := hcard x
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < (e x).card)
      have hne : {a | two x a}.Nonempty :=
        ⟨max (f p) (f q), p, hp, q, hq, hpq, subset_blockClosure e _ (le_max_left (f p) (f q)),
          subset_blockClosure e _ (le_max_right (f p) (f q))⟩
      exact ⟨wellFounded_lt.min _ hne, wellFounded_lt.min_mem _ hne,
        fun b hb hd => wellFounded_lt.not_lt_min _ hd hb⟩
    choose a ha hmin using hex
    let Λ : O → Set L := fun b => {l | l ∈ M b ∧ ∀ c < b, l ∉ M c}
    have hΛ : ∀ {b c l}, l ∈ Λ b → l ∈ Λ c → b = c := by
      intro b c l h1 h2
      rcases lt_trichotomy b c with h | h | h
      · exact absurd h1.1 (h2.2 b h)
      · exact h
      · exact absurd h2.1 (h1.2 c h)
    classical
    have key : ∀ b : O, ∃ g : {x : P // a x = b} → Λ b,
        (∀ x, (g x).1 ∈ e x.1) ∧ ∀ l, {x | g x = l}.Finite := by
      intro b
      suffices h : ∃ g : {x : P // a x = b} → Λ b,
          (∀ x, g x ∈ (e x.1).subtype (· ∈ Λ b)) ∧ ∀ l, {x | g x = l}.Finite by
        obtain ⟨g, hg, hfin⟩ := h
        exact ⟨g, fun x => Finset.mem_subtype.1 (hg x), hfin⟩
      refine ih (P := {x : P // a x = b}) (L := Λ b)
        (fun x => (e x.1).subtype (· ∈ Λ b)) ?_ ?_ ?_
      · rintro ⟨x, rfl⟩
        rw [Finset.card_subtype]
        have hsub : (e x : Set L) ⊆ M (a x) := by
          obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := ha x
          exact blockClosure_closed e _ hp hq hpq h1 h2
        have hone : ((e x).filter fun l => l ∉ Λ (a x)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro p hp q hq
          rw [Finset.mem_filter] at hp hq
          have aux : ∀ l ∈ e x, l ∉ Λ (a x) → ∃ c < a x, l ∈ M c := by
            intro l hl hn
            by_contra hcon
            push Not at hcon
            exact hn ⟨hsub hl, hcon⟩
          obtain ⟨c, hc1, hc2⟩ := aux p hp.1 hp.2
          obtain ⟨d, hd1, hd2⟩ := aux q hq.1 hq.2
          by_contra hpq
          exact hmin x (max c d) (max_lt hc1 hd1) ⟨p, hp.1, q, hq.1, hpq,
            hMmono (le_max_left c d) hc2, hMmono (le_max_right c d) hd2⟩
        have hsum := Finset.card_filter_add_card_filter_not (s := e x) (fun l => l ∈ Λ (a x))
        have hx := hcard x
        change n + 2 ≤ ((e x).filter fun l => l ∈ Λ (a x)).card
        omega
      · intro x y hxy p hp q hq hp' hq'
        rw [Finset.mem_subtype] at hp hq hp' hq'
        exact Subtype.ext (he x.1 y.1 (fun h => hxy (Subtype.ext h)) _ hp _ hq hp' hq')
      · exact (mk_le_mk_of_subset (s := Λ b) (t := M b) fun l hl => hl.1).trans (hMcard b)
    choose g hg hfin using key
    refine ⟨fun x => (g (a x) ⟨x, rfl⟩).1, fun x => hg _ _, fun l => ?_⟩
    rcases Set.eq_empty_or_nonempty {x | (g (a x) ⟨x, rfl⟩).1 = l} with h | ⟨x₀, hx₀⟩
    · rw [h]; exact Set.finite_empty
    · have hl : l ∈ Λ (a x₀) := by
        have := (g (a x₀) ⟨x₀, rfl⟩).2
        rwa [show (g (a x₀) ⟨x₀, rfl⟩).1 = l from hx₀] at this
      refine ((hfin (a x₀) ⟨l, hl⟩).image Subtype.val).subset ?_
      intro x hx
      have hlx : l ∈ Λ (a x) := by
        have := (g (a x) ⟨x, rfl⟩).2
        rwa [show (g (a x) ⟨x, rfl⟩).1 = l from hx] at this
      have hax : a x = a x₀ := hΛ hlx hl
      refine ⟨⟨x, hax⟩, Subtype.ext ?_, rfl⟩
      have gen : ∀ b (h : a x = b), (g b ⟨x, h⟩).1 = l := by
        rintro _ rfl; exact hx
      exact gen _ hax

end Clouds.Proofs
