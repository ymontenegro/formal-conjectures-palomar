/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigCases.States
public import KonigCases.Levels

/-!
# Strongly maximal chains

The union of the segments is strongly maximal when the incomparability graph is connected. The
general case follows by taking the union over the connected components.
-/

@[expose] public section

universe u

open Filter

namespace KonigSpecialCases

variable {P : Type u}

/-- One step upwards. -/
theorem step_up [PartialOrder P] (h1 : H1 P) (h2 : H2 P) (h2' : H2' P) {W : ℕ → Set P}
    (hW : IsWindow W) {F : Finset P} (hF : F.Nonempty) {t b : Prop} (h : IsState W F t b) :
    ∃ (F' : Finset P) (t' : Prop), F ⊆ F' ∧ IsState W F' t' b ∧ (t → t') ∧
      (t' ∨ ∃ p ∈ F', ∀ f ∈ F, f < p) := by
  by_cases ht : t
  · exact ⟨F, t, subset_rfl, h, id, Or.inl ht⟩
  · rw [eq_false ht] at h
    rcases extend_up h1 h2 h2' hW hF h with q | ⟨p, hp, F', hF', hpF, q⟩
    · exact ⟨F, True, subset_rfl, q, fun _ => trivial, Or.inl trivial⟩
    · exact ⟨F', False, hF', q, ht, Or.inr ⟨p, hpF, hp⟩⟩

/-- One step in both directions. -/
theorem step [i : PartialOrder P] (h1 : H1 P) (h2 : H2 P) (h2' : H2' P) {W : ℕ → Set P}
    (hW : IsWindow W) {F : Finset P} (hF : F.Nonempty) {t b : Prop} (h : IsState W F t b) :
    ∃ (F' : Finset P) (t' b' : Prop), F ⊆ F' ∧ IsState W F' t' b' ∧ (t → t') ∧ (b → b') ∧
      (t' ∨ ∃ p ∈ F', ∀ f ∈ F, f < p) ∧ (b' ∨ ∃ p ∈ F', ∀ f ∈ F, p < f) := by
  obtain ⟨F₁, t', a1, a2, a3, a4⟩ := step_up h1 h2 h2' hW hF h
  obtain ⟨F₂, b', c1, c2, c3, c4⟩ := @step_up P (inv i) (h1_inv h1) (h2_inv h2') (h2'_inv h2) W
    (isWindow_inv hW) F₁ (hF.mono a1) b t' (isState_inv a2)
  refine ⟨F₂, t', b', a1.trans c1, isState_of_inv c2, a3, c3, ?_, ?_⟩
  · exact a4.imp id fun ⟨p, hp, q⟩ => ⟨p, c1 hp, q⟩
  · exact c4.imp id fun ⟨p, hp, q⟩ => ⟨p, hp, fun f hf => q f (a1 hf)⟩

/-- Above each element there is, for almost all `k`, an element of `F k`, unless `F k` is closed. -/
theorem eventually_guarded [PartialOrder P] (h1 : H1 P) (hc : IncConnected P) (F : ℕ → Finset P)
    (t : ℕ → Prop)
    (hF : Monotone F) (ht : ∀ k, t k → t (k + 1))
    (hs : ∀ k, t (k + 1) ∨ ∃ p ∈ F (k + 1), ∀ f ∈ F k, f < p) (y : P) :
    ∀ᶠ k in atTop, t k ∨ ∃ p ∈ F k, y < p := by
  by_cases h : ∃ k, t k
  · obtain ⟨k, hk⟩ := h
    refine eventually_atTop.2 ⟨k, fun n hn => Or.inl ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact hk
    | succ n _ ih => exact ht n ih
  · push Not at h
    choose p hp hpF using fun k => (hs k).resolve_left (h (k + 1))
    have hm : StrictMono p := strictMono_nat_of_lt_succ fun k => hpF (k + 1) _ (hp k)
    obtain ⟨n, hn⟩ := eventually_atTop.1 (eventually_lt h1 hc p hm y)
    exact eventually_atTop.2 ⟨n + 1, fun k hk => Or.inr ⟨p n, hF hk (hp n), hn n le_rfl⟩⟩

/-- Existence of a strongly maximal chain when the incomparability graph is connected. -/
theorem exists_stronglyMaximal_of_connected [i : PartialOrder P] (h1 : H1 P) (h2 : H2 P)
    (h2' : H2' P) (hc : IncConnected P)
    (o : P) : ∃ C : Set P, IsChain (· ≤ ·) C ∧ StronglyMaximal C := by
  classical
  obtain ⟨W, hW⟩ := exists_window h1 hc o
  obtain ⟨F₀, hF₀, hB₀⟩ := exists_initial h1 h2 h2' hW o
  let S := {s : Finset P × Prop × Prop // s.1.Nonempty ∧ IsState W s.1 s.2.1 s.2.2}
  have hstep : ∀ s : S, ∃ s' : S, s.1.1 ⊆ s'.1.1 ∧ (s.1.2.1 → s'.1.2.1) ∧ (s.1.2.2 → s'.1.2.2) ∧
      (s'.1.2.1 ∨ ∃ p ∈ s'.1.1, ∀ f ∈ s.1.1, f < p) ∧
      (s'.1.2.2 ∨ ∃ p ∈ s'.1.1, ∀ f ∈ s.1.1, p < f) := by
    rintro ⟨⟨F, t, b⟩, hF, hB⟩
    obtain ⟨F', t', b', a1, a2, a3, a4, a5, a6⟩ := step h1 h2 h2' hW hF hB
    exact ⟨⟨⟨F', t', b'⟩, hF.mono a1, a2⟩, a1, a3, a4, a5, a6⟩
  choose next hn1 hn2 hn3 hn4 hn5 using hstep
  let st : ℕ → S := fun k => Nat.rec ⟨⟨F₀, False, False⟩, hF₀, hB₀⟩ (fun _ s => next s) k
  let F : ℕ → Finset P := fun k => (st k).1.1
  have hF : Monotone F := monotone_nat_of_le_succ fun k => hn1 (st k)
  have hne : ∀ k, (F k).Nonempty := fun k => (st k).2.1
  have hB : ∀ k, IsState W (F k) (st k).1.2.1 (st k).1.2.2 := fun k => (st k).2.2
  have gs := eventually_guarded h1 hc F (fun k => (st k).1.2.1) hF
      (fun k => hn2 (st k)) fun k => hn4 (st k)
  have gi : ∀ y, ∀ᶠ k in atTop, (st k).1.2.2 ∨ ∃ p ∈ F k, p < y :=
    @eventually_guarded P (inv i) (h1_inv h1) (incConnected_inv hc) F (fun k => (st k).1.2.2) hF
      (fun k => hn3 (st k)) fun k => hn5 (st k)
  let C : Set P := {x | ∃ k, x ∈ F k}
  have hsub : ∀ s : Finset P, (s : Set P) ⊆ C → ∀ᶠ k in atTop, s ⊆ F k := by
    intro s hs
    have : ∀ᶠ k in atTop, ∀ x ∈ s, x ∈ F k := by
      refine (Filter.eventually_all_finset s).2 fun x hx => ?_
      obtain ⟨k, hk⟩ := hs hx
      exact eventually_atTop.2 ⟨k, fun n hn => hF hn hk⟩
    exact this
  refine ⟨C, ?_, ?_⟩
  · rintro x ⟨k, hk⟩ y ⟨l, hl⟩ hxy
    obtain ⟨m, E, hO, hT⟩ := (hB (max k l)).exists
    exact hO.1 (hT.1 (hF (le_max_left _ _) hk)) (hT.1 (hF (le_max_right _ _) hl)) hxy
  · intro R Q hR hQ hch
    obtain ⟨k, hRk, hsk, hik⟩ := ((hsub R hR).and
      (((Filter.eventually_all_finset Q).2 fun q _ => gs q).and
        ((Filter.eventually_all_finset Q).2 fun q _ => gi q))).exists
    obtain ⟨m, ⟨E, hO, hFE, hT, hTt, hTb⟩, hQW⟩ := ((hB k).and_eventually
      ((Filter.eventually_all_finset Q).2 fun q _ => hW.2.1 q)).exists
    obtain ⟨f₀, hf₀⟩ := hne k
    -- outside `F k`, the elements of `E` are strictly comparable with `Q`
    have hout : ∀ e ∈ E, e ∉ F k → ∀ q ∈ Q, e < q ∨ q < e := by
      intro e he heF q hq
      rcases hT e he heF with h | h
      · rcases hik q hq with hb | ⟨p, hp, hpq⟩
        · obtain ⟨f, hf, hfe⟩ := hTb hb e he
          exact absurd (h f hf) (not_lt_of_ge hfe)
        · exact Or.inl ((h p hp).trans hpq)
      · rcases hsk q hq with ht | ⟨p, hp, hpq⟩
        · obtain ⟨f, hf, hfe⟩ := hTt ht e he
          exact absurd (h f hf) (not_lt_of_ge hfe)
        · exact Or.inr (hpq.trans (h p hp))
    have hdisj : Disjoint (E \ R) Q := by
      rw [Finset.disjoint_left]
      intro q hqE hq
      by_cases hqF : q ∈ F k
      · exact hQ hq ⟨k, hqF⟩
      · rcases hout q (Finset.mem_sdiff.1 hqE).1 hqF q hq with h | h <;> exact lt_irrefl q h
    have hEQ : ∀ e ∈ E \ R, ∀ q ∈ Q, e ≤ q ∨ q ≤ e := by
      intro e he q hq
      obtain ⟨he, heR⟩ := Finset.mem_sdiff.1 he
      by_cases heF : e ∈ F k
      · exact hch.total (Or.inl ⟨⟨k, heF⟩, heR⟩) (Or.inr hq)
      · exact (hout e he heF q hq).imp le_of_lt le_of_lt
    have hcard := hO.2.2 (E \ R ∪ Q) (by
      intro a ha b hb hab
      rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
      · exact hO.1 (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 hb).1 hab
      · exact hEQ a ha b hb
      · exact (hEQ b hb a ha).symm
      · exact hch (Or.inr ha) (Or.inr hb) hab) (by
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact hO.2.1 e (Finset.mem_sdiff.1 he).1
      · exact hQW e he)
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have := Finset.card_sdiff_add_card_eq_card (hRk.trans hFE)
    omega

/-! ### Reduction to connected components -/

/-- The two properties pass to suborders. -/
theorem h1_sub [PartialOrder P] (h : H1 P) (p : P → Prop) : H1 {x // p x} := by
  classical
  intro x
  obtain ⟨d, hd⟩ := h x.1
  refine ⟨d, fun s hs hc => ?_⟩
  have := hd (s.map (Function.Embedding.subtype p)) (by
    intro a ha b hb hab
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
    exact hs ha' hb' fun h => hab (by rw [h])) (by
    intro c hcs
    obtain ⟨c, hcs', rfl⟩ := Finset.mem_map.1 hcs
    exact hc c hcs')
  rwa [Finset.card_map] at this

theorem h2_sub [PartialOrder P] (h : H2 P) (p : P → Prop) : H2 {x // p x} :=
  fun ⟨a, b, ha, hb, hab, hn⟩ => h ⟨fun n => (a n).1, fun n => (b n).1, ha, hb, hab, hn⟩

theorem h2'_sub [PartialOrder P] (h : H2' P) (p : P → Prop) : H2' {x // p x} :=
  fun ⟨a, b, ha, hb, hab, hn⟩ => h ⟨fun n => (a n).1, fun n => (b n).1, ha, hb, hab, hn⟩

theorem exists_stronglyMaximal [PartialOrder P] (h1 : H1 P) (h2 : H2 P) (h2' : H2' P) :
    ∃ C : Set P, IsChain (· ≤ ·) C ∧ StronglyMaximal C := by
  classical
  let r : Setoid P := ⟨Relation.ReflTransGen Inc, fun _ => Relation.ReflTransGen.refl,
    fun h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ k ih => exact Relation.ReflTransGen.head k.symm ih, fun h k => h.trans k⟩
  let π : P → Quotient r := Quotient.mk r
  have hcon : ∀ q : Quotient r, IncConnected {x // π x = q} := by
    rintro q ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : Relation.ReflTransGen Inc x y := Quotient.exact (hx.trans hy.symm)
    have : ∀ y, Relation.ReflTransGen Inc x y → (∀ z, Relation.ReflTransGen Inc x z → π z = q) →
        ∀ hy : π y = q, Relation.ReflTransGen Inc (⟨x, hx⟩ : {x // π x = q}) ⟨y, hy⟩ := by
      intro y h hall
      induction h with
      | refl => exact fun _ => Relation.ReflTransGen.refl
      | tail h k ih => exact fun _ => (ih (hall _ h)).tail k
    exact this y hxy (fun z hz => (Quotient.sound (s := r) hz).symm.trans hx) hy
  have hex : ∀ q : Quotient r, ∃ C : Set {x // π x = q}, IsChain (· ≤ ·) C ∧
      StronglyMaximal C := fun q => by
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    exact exists_stronglyMaximal_of_connected (h1_sub h1 _) (h2_sub h2 _) (h2'_sub h2' _) (hcon q)
        ⟨x, hx⟩
  choose D hD hDm using hex
  have hmem : ∀ q (x : P) (hx : π x = q), (⟨x, rfl⟩ : {y // π y = π x}) ∈ D (π x) ↔
      (⟨x, hx⟩ : {y // π y = q}) ∈ D q := by
    rintro q x rfl
    rfl
  refine ⟨{x | (⟨x, rfl⟩ : {y // π y = π x}) ∈ D (π x)}, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases h : π x = π y
    · exact hD (π y) ((hmem _ x h).1 hx) hy fun e => hxy (congrArg Subtype.val e)
    · by_contra hcon
      push Not at hcon
      exact h (Quotient.sound (Relation.ReflTransGen.single hcon))
  · intro R Q hR hQ hch
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := (R ∪ Q).image π) (s := Q)
        fun x hx => Finset.mem_coe.2 (Finset.mem_image_of_mem π (Finset.mem_union_right _ hx)),
      Finset.card_eq_sum_card_fiberwise (f := π) (t := (R ∪ Q).image π) (s := R)
        fun x hx => Finset.mem_coe.2 (Finset.mem_image_of_mem π (Finset.mem_union_left _ hx))]
    refine Finset.sum_le_sum fun q _ => ?_
    have := hDm q (R.subtype fun x => π x = q) (Q.subtype fun x => π x = q)
      (fun x hx => (hmem q x.1 x.2).1 (hR (Finset.mem_subtype.1 hx)))
      (fun x hx hxD => hQ (Finset.mem_subtype.1 hx) ((hmem q x.1 x.2).2 hxD)) (by
        have hcl : ∀ a : {x // π x = q}, a ∈ D q \ ↑(R.subtype fun x => π x = q) ∪
            ↑(Q.subtype fun x => π x = q) →
            a.1 ∈ {x | (⟨x, rfl⟩ : {y // π y = π x}) ∈ D (π x)} \ ↑R ∪ (Q : Set P) := by
          rintro a (⟨ha, haR⟩ | ha)
          · exact Or.inl ⟨(hmem q a.1 a.2).2 ha, fun h => haR (Finset.mem_subtype.2 h)⟩
          · exact Or.inr (Finset.mem_subtype.1 ha)
        intro a ha b hb hab
        exact hch (hcl a ha) (hcl b hb) fun h => hab (Subtype.ext h))
    rwa [Finset.card_subtype, Finset.card_subtype] at this

/-- The theorem on orders: a chain and a partition into antichains that all meet it. -/
theorem chain_partition [PartialOrder P]
    (h : ∀ x : P, {A : Set P | IsMaxAntichain (· ≤ ·) A ∧ x ∈ A}.Finite) :
    ∃ (C : Set P) (𝒜 : Set (Set P)),
      IsChain (· ≤ ·) C ∧
      (∀ A ∈ 𝒜, IsAntichain (· ≤ ·) A) ∧
      (∅ ∉ 𝒜 ∧ ∀ x : P, ∃! A, A ∈ 𝒜 ∧ x ∈ A) ∧
      ∀ A ∈ 𝒜, ∃! c, c ∈ A ∧ c ∈ C := by
  obtain ⟨C, hC, hm⟩ := exists_stronglyMaximal (h1_of_finite h) (h2_of_finite h)
    (h2'_of_finite h)
  obtain ⟨𝒜, hA⟩ := spine_of_stronglyMaximal (h1_of_finite h) hC hm
  exact ⟨C, 𝒜, hC, hA⟩

end KonigSpecialCases
