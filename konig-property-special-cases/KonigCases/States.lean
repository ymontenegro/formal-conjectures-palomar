/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigCases.Substitution

/-!
# Segments of optimal chains

The strongly maximal chain is built from finite segments that lie in an optimal chain of infinitely
many windows. This file proves that such a segment exists and that it can be extended.
-/

@[expose] public section

universe u

open Filter

namespace KonigSpecialCases

variable {P : Type u}

/-- `E` is a chain of maximum size inside `W m`. -/
def IsOptimal [PartialOrder P] (W : ℕ → Set P) (m : ℕ) (E : Finset P) : Prop :=
  IsChain (· ≤ ·) (E : Set P) ∧ (∀ e ∈ E, e ∈ W m) ∧
    ∀ D : Finset P, IsChain (· ≤ ·) (D : Set P) → (∀ e ∈ D, e ∈ W m) → D.card ≤ E.card

/-- `F` is a segment of `E`; `t` and `b` say that `F` is closed above and below. -/
def IsSegment [PartialOrder P] (F E : Finset P) (t b : Prop) : Prop :=
  F ⊆ E ∧ (∀ e ∈ E, e ∉ F → (∀ f ∈ F, e < f) ∨ ∀ f ∈ F, f < e) ∧
    (t → ∀ e ∈ E, ∃ f ∈ F, e ≤ f) ∧ (b → ∀ e ∈ E, ∃ f ∈ F, f ≤ e)

/-- `F` is a segment of an optimal chain for infinitely many `m`. -/
def IsState [PartialOrder P] (W : ℕ → Set P) (F : Finset P) (t b : Prop) : Prop :=
  ∃ᶠ m in atTop, ∃ E, IsOptimal W m E ∧ IsSegment F E t b

theorem isOptimal_inv [i : PartialOrder P] {W : ℕ → Set P} {m : ℕ} {E : Finset P}
    (h : IsOptimal W m E) :
    @IsOptimal P (inv i) W m E :=
  ⟨chain_inv h.1, h.2.1, fun D hD => h.2.2 D (chain_of_inv hD)⟩

theorem isOptimal_of_inv [i : PartialOrder P] {W : ℕ → Set P} {m : ℕ} {E : Finset P}
    (h : @IsOptimal P (inv i) W m E) : IsOptimal W m E :=
  ⟨chain_of_inv h.1, h.2.1, fun D hD => h.2.2 D (chain_inv hD)⟩

theorem isState_inv [i : PartialOrder P] {W : ℕ → Set P} {F : Finset P} {t b : Prop}
    (h : IsState W F t b) : @IsState P (inv i) W F b t :=
  h.mono fun _ ⟨E, hE, h1, h2, h3, h4⟩ =>
    ⟨E, isOptimal_inv hE, h1, fun e he hf => (h2 e he hf).symm, h4, h3⟩

theorem isState_of_inv [i : PartialOrder P] {W : ℕ → Set P} {F : Finset P} {t b : Prop}
    (h : @IsState P (inv i) W F b t) : IsState W F t b :=
  h.mono fun _ ⟨E, hE, h1, h2, h3, h4⟩ =>
    ⟨E, isOptimal_of_inv hE, h1, fun e he hf => (h2 e he hf).symm, h4, h3⟩

variable [PartialOrder P] {W : ℕ → Set P}

theorem exists_optimal (hW : IsWindow W) (m : ℕ) : ∃ E, IsOptimal W m E := by
  classical
  obtain ⟨d, hd⟩ := hW.2.2 m
  let p : ℕ → Prop := fun k => ∃ E : Finset P, IsChain (· ≤ ·) (E : Set P) ∧
    (∀ e ∈ E, e ∈ W m) ∧ E.card = k
  have h0 : p 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨E, h1, h2, h3⟩ := Nat.findGreatest_spec (P := p) (Nat.zero_le d) h0
  refine ⟨E, h1, h2, fun D hD hDW => ?_⟩
  rw [h3]
  exact Nat.le_findGreatest (hd D hD hDW) ⟨D, hD, hDW, rfl⟩

/-- An element of the window comparable with all of an optimal chain belongs to it. -/
theorem IsOptimal.mem {m : ℕ} {E : Finset P} (h : IsOptimal W m E) {y : P} (hy : y ∈ W m)
    (hc : ∀ e ∈ E, y ≤ e ∨ e ≤ y) : y ∈ E := by
  classical
  by_contra hn
  have := h.2.2 (insert y E) (by
    rw [Finset.coe_insert]
    exact h.1.insert fun b hb _ => hc b hb) (by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact hy
    · exact h.2.1 e he)
  rw [Finset.card_insert_of_notMem hn] at this
  omega

theorem IsOptimal.cmp {m : ℕ} {E : Finset P} (h : IsOptimal W m E) {a b : P} (ha : a ∈ E)
    (hb : b ∈ E)
    (hab : a ≠ b) : a < b ∨ b < a := by
  rcases h.1 ha hb hab with q | q
  · exact Or.inl (lt_of_le_of_ne q hab)
  · exact Or.inr (lt_of_le_of_ne q hab.symm)

open Classical in
theorem IsOptimal.replace {m : ℕ} {E : Finset P} (h : IsOptimal W m E) {a p : P} (ha : a ∈ E)
    (hp : p ∈ W m)
    (hs : ∀ e ∈ E, (a < e → p < e) ∧ (e < a → e < p)) : IsOptimal W m (insert p (E.erase a)) := by
  have hcmp : ∀ e ∈ E.erase a, p < e ∨ e < p := by
    intro e he
    obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
    rcases h.cmp ha he hne.symm with q | q
    · exact Or.inl ((hs e he).1 q)
    · exact Or.inr ((hs e he).2 q)
  have hn : p ∉ E.erase a := fun q => (hcmp p q).elim (lt_irrefl p) (lt_irrefl p)
  refine ⟨?_, ?_, fun D hD hDW => ?_⟩
  · rw [Finset.coe_insert]
    exact (h.1.mono (by simp)).insert fun b hb _ =>
      (hcmp b hb).imp le_of_lt le_of_lt
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact hp
    · exact h.2.1 e (Finset.mem_erase.1 he).2
  · rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one ha]
    exact h.2.2 D hD hDW

/-- From infinitely many `m` to a nonprincipal ultrafilter. -/
theorem exists_ultrafilter {p : ℕ → Prop} (h : ∃ᶠ m in atTop, p m) :
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop ∧ ∀ᶠ m in 𝒰, p m := by
  have : NeBot (atTop ⊓ 𝓟 {m | p m}) := Filter.frequently_mem_iff_neBot.1 h
  have hle := Ultrafilter.of_le (atTop ⊓ 𝓟 {m | p m})
  exact ⟨_, hle.trans inf_le_left, hle.trans inf_le_right (mem_principal_self _)⟩

/-- A segment that is not closed above can be extended or closed. -/
theorem extend_up (h1 : H1 P) (h2 : H2 P) (h2' : H2' P) (hW : IsWindow W) {F : Finset P}
    (hF : F.Nonempty) {b : Prop} (h : IsState W F False b) :
    IsState W F True b ∨ ∃ p, (∀ f ∈ F, f < p) ∧ ∃ F' : Finset P, F ⊆ F' ∧ p ∈ F' ∧
      IsState W F' False b := by
  classical
  by_cases ht : IsState W F True b
  · exact Or.inl ht
  right
  obtain ⟨𝒰, h𝒰, hE⟩ := exists_ultrafilter h
  have hnt := h𝒰 (Filter.not_frequently.1 ht)
  obtain ⟨f₀, hf₀⟩ := hF
  -- choice of `E m` and of the next element `u m`
  have hex : ∀ m, ∃ (E : Finset P) (a : P),
      ((∃ E, IsOptimal W m E ∧ IsSegment F E False b) ∧ ¬ ∃ E, IsOptimal W m E ∧
          IsSegment F E True b) →
      IsOptimal W m E ∧ IsSegment F E False b ∧ a ∈ E ∧ (∀ f ∈ F, f < a) ∧
        ∀ e ∈ E, (∀ f ∈ F, f < e) → a ≤ e := by
    intro m
    by_cases hm : (∃ E, IsOptimal W m E ∧ IsSegment F E False b) ∧ ¬ ∃ E, IsOptimal W m E ∧
        IsSegment F E True b
    · obtain ⟨⟨E, hO, hT⟩, hno⟩ := hm
      have : ∃ e ∈ E, ∀ f ∈ F, f < e := by
        by_contra hcon
        push Not at hcon
        refine hno ⟨E, hO, hT.1, hT.2.1, fun _ e he => ?_, hT.2.2.2⟩
        by_cases heF : e ∈ F
        · exact ⟨e, heF, le_rfl⟩
        · rcases hT.2.1 e he heF with q | q
          · exact ⟨f₀, hf₀, (q f₀ hf₀).le⟩
          · obtain ⟨f, hf, hn⟩ := hcon e he
            exact absurd (q f hf) hn
      obtain ⟨e, he, hef⟩ := this
      obtain ⟨a, ha, hmin⟩ := exists_least (E.filter fun e => ∀ f ∈ F, f < e)
        ⟨e, Finset.mem_filter.2 ⟨he, hef⟩⟩ (hO.1.mono fun x hx => (Finset.mem_filter.1 hx).1)
      obtain ⟨haE, haF⟩ := Finset.mem_filter.1 ha
      exact ⟨E, a, fun _ => ⟨hO, hT, haE, haF, fun e he q =>
        hmin e (Finset.mem_filter.2 ⟨he, q⟩)⟩⟩
    · exact ⟨∅, f₀, fun q => absurd q hm⟩
  choose E u hEu using hex
  have good : ∀ᶠ m in 𝒰, IsOptimal W m (E m) ∧ IsSegment F (E m) False b ∧ u m ∈ E m ∧
      (∀ f ∈ F, f < u m) ∧
      ∀ e ∈ E m, (∀ f ∈ F, f < e) → u m ≤ e :=
    (hE.and hnt).mono fun m hm => hEu m hm
  -- if `F < y < u n` and `y` is in the window `n`, then `y` could be inserted
  have key : ∀ n y, (IsOptimal W n (E n) ∧ IsSegment F (E n) False b ∧ u n ∈ E n ∧
      (∀ f ∈ F, f < u n) ∧
      ∀ e ∈ E n, (∀ f ∈ F, f < e) → u n ≤ e) → y ∈ W n → (∀ f ∈ F, f < y) → ¬ y < u n := by
    rintro n y ⟨hO, hT, hu, huF, hmin⟩ hy hyF hlt
    have : y ∈ E n := hO.mem hy fun e he => by
      by_cases heF : e ∈ F
      · exact Or.inr (hyF e heF).le
      · rcases hT.2.1 e he heF with q | q
        · exact Or.inr ((q f₀ hf₀).trans (hyF f₀ hf₀)).le
        · exact Or.inl (hlt.le.trans (hmin e he q))
    exact not_le_of_gt hlt (hmin y this hyF)
  have hu1 : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, ¬ u n < u m := by
    filter_upwards [good] with n hn
    filter_upwards [good, h𝒰 (hW.2.1 (u n))] with m hm hWm
    exact key m (u n) hm hWm hn.2.2.2.1
  have hu2 : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, ¬ u m < u n := by
    filter_upwards [good] with n hn
    filter_upwards [good] with m hm hlt
    exact key n (u m) hn (hW.1 n f₀ (u m) (u n) (hn.1.2.1 _ (hn.2.1.1 hf₀)) (hn.1.2.1 _ hn.2.2.1)
      (hm.2.2.2.1 f₀ hf₀).le hlt.le) hm.2.2.2.1 hlt
  obtain ⟨p, hp⟩ := substitution h1 h2 h2' hW 𝒰 h𝒰 u E (good.mono fun m hm => hm.1.1) hu1 hu2
  have hpF : ∀ f ∈ F, f < p := by
    obtain ⟨m, hm, hg⟩ := (hp.and good).exists
    exact fun f hf => (hm.2 f (hg.2.1.1 hf)).2 (hg.2.2.2.1 f hf)
  refine ⟨p, hpF, insert p F, Finset.subset_insert _ _, Finset.mem_insert_self _ _, ?_⟩
  refine Frequently.filter_mono (Eventually.frequently ?_) h𝒰
  filter_upwards [hp, good] with m ⟨hpW, hs⟩ ⟨hO, hT, hu, huF, hmin⟩
  refine ⟨_, hO.replace hu hpW hs, ?_, ?_, False.elim, ?_⟩
  · refine Finset.insert_subset_insert _ fun f hf => Finset.mem_erase.2 ⟨(huF f hf).ne, hT.1 hf⟩
  · intro e he heF
    rw [Finset.mem_insert, not_or] at heF
    obtain ⟨hne, heE⟩ := Finset.mem_erase.1 ((Finset.mem_insert.1 he).resolve_left heF.1)
    rcases hT.2.1 e heE heF.2 with q | q
    · refine Or.inl fun f hf => ?_
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact (q f₀ hf₀).trans (hpF f₀ hf₀)
      · exact q f hf
    · refine Or.inr fun f hf => ?_
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact (hs e heE).1 (lt_of_le_of_ne (hmin e heE q) hne.symm)
      · exact q f hf
  · intro hb e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨e, Finset.mem_insert_self _ _, le_rfl⟩
    · obtain ⟨f, hf, q⟩ := hT.2.2.2 hb e (Finset.mem_erase.1 he).2
      exact ⟨f, Finset.mem_insert_of_mem hf, q⟩

/-- A first segment exists. -/
theorem exists_initial (h1 : H1 P) (h2 : H2 P) (h2' : H2' P) (hW : IsWindow W) (o : P) :
    ∃ F : Finset P, F.Nonempty ∧ IsState W F False False := by
  classical
  have tr : ∀ {m E x}, IsOptimal W m E → x ∈ E → IsSegment {x} E False False := by
    intro m E x hO hx
    refine ⟨by simpa using hx, fun e he hne => ?_, False.elim, False.elim⟩
    simpa using hO.cmp he hx (by simpa using hne)
  by_cases h : ∃ᶠ m in atTop, ∃ E, IsOptimal W m E ∧ o ∈ E
  · exact ⟨{o}, by simp, h.mono fun m ⟨E, hO, ho⟩ => ⟨E, hO, tr hO ho⟩⟩
  rw [Filter.not_frequently] at h
  choose E hE using exists_optimal hW
  have hex : ∀ m, ∃ a, o ∈ W m → o ∉ E m → a ∈ E m ∧ (¬ a ≤ o ∧ ¬ o ≤ a) := by
    intro m
    by_cases hm : o ∈ W m ∧ o ∉ E m
    · by_contra hcon
      push Not at hcon
      refine hm.2 ((hE m).mem hm.1 fun e he => ?_)
      by_cases q : e ≤ o
      · exact Or.inr q
      · exact Or.inl ((hcon e).2.2 he q)
    · exact ⟨o, fun a b => absurd ⟨a, b⟩ hm⟩
  choose u hu using hex
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have good : ∀ᶠ m in 𝒰, u m ∈ E m ∧ u m ∈ {c | ¬ c ≤ o ∧ ¬ o ≤ c} := by
    filter_upwards [h𝒰 h, h𝒰 (hW.2.1 o)] with m a b
    exact hu m b fun q => a ⟨E m, hE m, q⟩
  have dec : ∀ r : ℕ → ℕ → Prop, ((∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, r n m) → False) →
      ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, ¬ r n m := by
    intro r hr
    simp only [Ultrafilter.eventually_not]
    exact hr
  obtain ⟨p, hp⟩ := substitution h1 h2 h2' hW 𝒰 h𝒰 u E (Eventually.of_forall fun m => (hE m).1)
    (dec _ (no_increasing 𝒰 (h1 o) u (good.mono fun _ q => q.2)))
    (dec _ (no_decreasing 𝒰 (h1 o) u (good.mono fun _ q => q.2)))
  refine ⟨{p}, by simp, Frequently.filter_mono (Eventually.frequently ?_) h𝒰⟩
  filter_upwards [hp, good] with m a b
  have := (hE m).replace b.1 a.1 a.2
  exact ⟨_, this, tr this (Finset.mem_insert_self _ _)⟩

end KonigSpecialCases
