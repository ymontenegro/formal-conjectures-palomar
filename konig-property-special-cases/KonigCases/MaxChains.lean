/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigCases.Dilworth

/-!
# Orders in which every element lies in finitely many maximal chains

The elements whose set of maximal chains is minimal by inclusion are enough, and each maximal chain
contains finitely many of them up to equivalence. The result then follows from Dilworth's theorem by
compactness.
-/

@[expose] public section

universe u

namespace KonigSpecialCases

variable {P : Type u} [PartialOrder P]

/-- The maximal chains through `x`. -/
def maxChains (x : P) : Set (Set P) := {K | IsMaxChain (· ≤ ·) K ∧ x ∈ K}

/-- Two maximal chains through `x` can be spliced at `x`. -/
theorem splice {C L : Set P} {x : P} (hC : C ∈ maxChains x) (hL : L ∈ maxChains x) :
    {z | (z ∈ C ∧ z ≤ x) ∨ (z ∈ L ∧ x ≤ z)} ∈ maxChains x := by
  obtain ⟨⟨hCc, hCm⟩, hxC⟩ := hC
  obtain ⟨⟨hLc, hLm⟩, hxL⟩ := hL
  have mem_of : ∀ {K : Set P}, IsChain (· ≤ ·) K → (∀ ⦃t⦄, IsChain (· ≤ ·) t → K ⊆ t → K = t) →
      ∀ z, (∀ k ∈ K, z ≤ k ∨ k ≤ z) → z ∈ K := by
    intro K hK hKm z hz
    rw [hKm (hK.insert fun b hb _ => hz b hb) (Set.subset_insert z K)]
    exact Set.mem_insert z K
  refine ⟨⟨?_, fun t ht hsub => Set.Subset.antisymm hsub fun z hz => ?_⟩, Or.inl ⟨hxC, le_rfl⟩⟩
  · rintro y (⟨h1, h2⟩ | ⟨h1, h2⟩) z (⟨h3, h4⟩ | ⟨h3, h4⟩) hyz
    · exact hCc h1 h3 hyz
    · exact Or.inl (h2.trans h4)
    · exact Or.inr (h4.trans h2)
    · exact hLc h1 h3 hyz
  · have hx : x ∈ t := hsub (Or.inl ⟨hxC, le_rfl⟩)
    rcases ht.total hz hx with q | q
    · refine Or.inl ⟨mem_of hCc hCm z fun c hc => ?_, q⟩
      rcases hCc.total hc hxC with r | r
      · exact ht.total hz (hsub (Or.inl ⟨hc, r⟩))
      · exact Or.inl (q.trans r)
    · refine Or.inr ⟨mem_of hLc hLm z fun c hc => ?_, q⟩
      rcases hLc.total hc hxL with r | r
      · exact Or.inr (r.trans q)
      · exact ht.total hz (hsub (Or.inr ⟨hc, r⟩))

theorem exists_maxChain_superset {S : Set P} (hS : IsChain (· ≤ ·) S) :
    ∃ K, IsMaxChain (· ≤ ·) K ∧ S ⊆ K := hS.exists_maxChain

/-- `x` has minimal type: no `maxChains y` is strictly contained in `maxChains x`. -/
def IsMinimalType (x : P) : Prop := ∀ y : P, maxChains y ⊆ maxChains x → maxChains x = maxChains y

/-- A maximal chain contains finitely many minimal types. -/
theorem finite_minimal_types (h : ∀ x : P, (maxChains x).Finite) {C : Set P}
    (hC : IsMaxChain (· ≤ ·) C) :
    {T | ∃ x ∈ C, IsMinimalType x ∧ maxChains x = T}.Finite := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · simp
  -- witnesses
  have hw : ∀ K : Set P, ∃ c, K ∈ maxChains o → K ≠ C → c ∈ C ∧ c ∉ K := by
    intro K
    by_cases hK : K ∈ maxChains o ∧ K ≠ C
    · by_contra hcon
      push Not at hcon
      exact hK.2 (hC.2 hK.1.1.1 fun c hc => (hcon c).2.2 hc).symm
    · exact ⟨o, fun a b => absurd ⟨a, b⟩ hK⟩
  choose w hw using hw
  let T : Finset P := insert o (((h o).toFinset.erase C).image w)
  have hTC : ∀ t ∈ T, t ∈ C := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ho
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hK
      exact (hw K ((h o).mem_toFinset.1 h2) h1).1
  have hoT : o ∈ T := Finset.mem_insert_self _ _
  -- a maximal chain that contains `T` is `C`
  have hT : ∀ K, IsMaxChain (· ≤ ·) K → (∀ t ∈ T, t ∈ K) → K = C := by
    intro K hK hsub
    by_contra hne
    have hKo : K ∈ maxChains o := ⟨hK, hsub o hoT⟩
    exact (hw K hKo hne).2 (hsub _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w
      (Finset.mem_erase.2 ⟨hne, (h o).mem_toFinset.2 hKo⟩))))
  obtain ⟨a, haT, ha⟩ := T.exists_minimal ⟨o, hoT⟩
  obtain ⟨b, hbT, hb⟩ := T.exists_maximal ⟨o, hoT⟩
  have hale : ∀ t ∈ T, a ≤ t := fun t ht =>
    (hC.1.total (hTC a haT) (hTC t ht)).elim id fun q => ha ht q
  have hbge : ∀ t ∈ T, t ≤ b := fun t ht =>
    (hC.1.total (hTC t ht) (hTC b hbT)).elim id fun q => hb ht q
  have haC := hTC a haT
  have hbC := hTC b hbT
  -- upper part
  have hup : ∀ x ∈ C, b ≤ x → IsMinimalType x → maxChains x = maxChains b := by
    intro x hx hbx hm
    refine hm b fun L hL => ⟨hL.1, ?_⟩
    have e := hT _ (splice ⟨hC, hbC⟩ hL).1 fun t ht => Or.inl ⟨hTC t ht, hbge t ht⟩
    have : x ∈ C := hx
    rw [← e] at this
    rcases this with ⟨-, q⟩ | ⟨q, -⟩
    · exact le_antisymm q hbx ▸ hL.2
    · exact q
  have hdown : ∀ x ∈ C, x ≤ a → IsMinimalType x → maxChains x = maxChains a := by
    intro x hx hxa hm
    refine hm a fun L hL => ⟨hL.1, ?_⟩
    have e := hT _ (splice hL ⟨hC, haC⟩).1 fun t ht => Or.inr ⟨hTC t ht, hale t ht⟩
    have : x ∈ C := hx
    rw [← e] at this
    rcases this with ⟨q, -⟩ | ⟨-, q⟩
    · exact q
    · exact le_antisymm hxa q ▸ hL.2
  -- middle part
  let S : Set (Set P) := {L | ∃ x ∈ C, a ≤ x ∧ x ≤ b ∧ L ∈ maxChains x}
  let E : P → Set P → Set P := fun x L => {z | (z ∈ C ∧ z ≤ x) ∨ (z ∈ L ∧ x ≤ z)}
  let J : P → Set P → Set P := fun x L => {z | (z ∈ L ∧ z ≤ x) ∨ (z ∈ C ∧ x ≤ z)}
  have hS : S.Finite := by
    have hcov : S ⊆ ⋃ p ∈ (maxChains a) ×ˢ (maxChains b),
        {L | ∃ x ∈ C, a ≤ x ∧ x ≤ b ∧ L ∈ maxChains x ∧ E x L = p.1 ∧ J x L = p.2} := by
      rintro L ⟨x, hx, hax, hxb, hL⟩
      refine Set.mem_iUnion₂.2 ⟨(E x L, J x L), ⟨?_, ?_⟩, x, hx, hax, hxb, hL, rfl, rfl⟩
      · exact ⟨(splice ⟨hC, hx⟩ hL).1, Or.inl ⟨haC, hax⟩⟩
      · exact ⟨(splice hL ⟨hC, hx⟩).1, Or.inr ⟨hbC, hxb⟩⟩
    refine (((h a).prod (h b)).biUnion fun p _ => ?_).subset hcov
    rcases Set.eq_empty_or_nonempty
      {L | ∃ x ∈ C, a ≤ x ∧ x ≤ b ∧ L ∈ maxChains x ∧ E x L = p.1 ∧ J x L = p.2} with q |
          ⟨L₀, x₀, hx₀, -, -, hL₀, e1, e2⟩
    · rw [q]
      exact Set.finite_empty
    · refine (h x₀).subset ?_
      rintro L ⟨x, hx, -, -, hL, e3, e4⟩
      refine ⟨hL.1, ?_⟩
      rcases hC.1.total hx₀ hx with q | q
      · have : x₀ ∈ J x L := by
          rw [e4, ← e2]
          exact Or.inl ⟨hL₀.2, le_rfl⟩
        rcases this with ⟨r, -⟩ | ⟨-, r⟩
        · exact r
        · exact le_antisymm r q ▸ hL.2
      · have : x₀ ∈ E x L := by
          rw [e3, ← e1]
          exact Or.inl ⟨hx₀, le_rfl⟩
        rcases this with ⟨-, r⟩ | ⟨r, -⟩
        · exact le_antisymm q r ▸ hL.2
        · exact r
  refine (hS.finite_subsets.union (Set.toFinite {maxChains a, maxChains b})).subset ?_
  rintro T ⟨x, hx, hm, rfl⟩
  rcases hC.1.total hx haC with q | q
  · exact Or.inr (Or.inl (hdown x hx q hm))
  · rcases hC.1.total hx hbC with r | r
    · exact Or.inl fun L hL => ⟨x, hx, q, r, hL⟩
    · exact Or.inr (Or.inr (hup x hx r hm))

/-- Below every type there is a minimal one. -/
theorem exists_minimal_type (h : ∀ x : P, (maxChains x).Finite) (x : P) : ∃ y, IsMinimalType y ∧
    maxChains y ⊆ maxChains x := by
  have : ∀ n : ℕ, ∀ x : P, (maxChains x).ncard = n → ∃ y, IsMinimalType y ∧
      maxChains y ⊆ maxChains x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      by_cases hm : IsMinimalType x
      · exact ⟨x, hm, subset_rfl⟩
      · unfold IsMinimalType at hm
        push Not at hm
        obtain ⟨y, hy, hne⟩ := hm
        have hlt := Set.ncard_lt_ncard (hy.ssubset_of_ne (Ne.symm hne)) (h x)
        obtain ⟨z, hz, hzy⟩ := ih _ (hx ▸ hlt) y rfl
        exact ⟨z, hz, hzy.trans hy⟩
  exact this _ x rfl

theorem antichain_partition (h : ∀ x : P, (maxChains x).Finite) :
    ∃ (A : Set P) (𝒞 : Set (Set P)), IsAntichain (· ≤ ·) A ∧ (∀ K ∈ 𝒞, IsChain (· ≤ ·) K) ∧
      (∅ ∉ 𝒞 ∧ ∀ x : P, ∃! K, K ∈ 𝒞 ∧ x ∈ K) ∧ ∀ K ∈ 𝒞, ∃! a, a ∈ K ∧ a ∈ A := by
  classical
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨∅, ∅, by simp, by simp, ⟨by simp, fun x => isEmptyElim x⟩, by simp⟩
  -- one representative for each minimal type
  have hrep : ∀ T : Set (Set P), ∃ y : P, (∃ x : P, IsMinimalType x ∧ maxChains x = T) →
      IsMinimalType y ∧ maxChains y = T := by
    intro T
    by_cases hT : ∃ x : P, IsMinimalType x ∧ maxChains x = T
    · obtain ⟨x, hx⟩ := hT
      exact ⟨x, fun _ => hx⟩
    · exact ⟨hP.some, fun q => absurd q hT⟩
  choose rep hrep using hrep
  let Q : Set P := {x | IsMinimalType x ∧ rep (maxChains x) = x}
  have hQinj : ∀ x ∈ Q, ∀ y ∈ Q, maxChains x = maxChains y → x = y := by
    intro x hx y hy he
    rw [← hx.2, ← hy.2, he]
  have hQex : ∀ x : P, ∃ y ∈ Q, maxChains y ⊆ maxChains x := by
    intro x
    obtain ⟨y, hy, hyx⟩ := exists_minimal_type h x
    obtain ⟨h1, h2⟩ := hrep (maxChains y) ⟨y, hy, rfl⟩
    exact ⟨rep (maxChains y), ⟨h1, by rw [h2]⟩, h2.trans_subset hyx⟩
  have hQC : ∀ C : Set P, IsMaxChain (· ≤ ·) C → (Q ∩ C).Finite := by
    intro C hC
    refine Set.Finite.of_finite_image (f := maxChains) ((finite_minimal_types h hC).subset ?_) ?_
    · rintro T ⟨x, ⟨hxQ, hxC⟩, rfl⟩
      exact ⟨x, hxC, hxQ.1, rfl⟩
    · exact fun x hx y hy he => hQinj x hx.1 y hy.1 he
  -- finite solutions
  have hfin : ∀ t : Finset (P ⊕ Set P), ∃ χ : P ⊕ Set P → Bool,
      (∀ x y, χ (.inl x) = true → χ (.inl y) = true → x ≠ y → ¬ x ≤ y) ∧
      (∀ x ∈ Q, .inl x ∈ t → ∃ D ∈ maxChains x, χ (.inr D) = true) ∧
      (∀ x, χ (.inl x) = true → ∀ D ∈ maxChains x, ∀ D' ∈ maxChains x, χ (.inr D) = true →
        χ (.inr D') = true → D = D') ∧
      (∀ D, χ (.inr D) = true → ∃ a ∈ Q, a ∈ D ∧ χ (.inl a) = true) := by
    intro t
    let F : Finset P := (t.toLeft).filter (· ∈ Q)
    have hF : ∀ x, x ∈ F ↔ .inl x ∈ t ∧ x ∈ Q := by
      intro x
      simp [F]
    obtain ⟨A, f, hAF, hA, hlt, hch⟩ := dilworth F
    have hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y := by
      intro x hx y hy he
      by_contra hxy
      rcases hch x (hAF hx) y (hAF hy) he with q | q
      · exact hA hx hy hxy q
      · exact hA hy hx (Ne.symm hxy) q
    have hsurj : ∀ i < A.card, ∃ x ∈ A, f x = i := by
      intro i hi
      have himg : A.image f = Finset.range A.card := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro n hn
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
          exact Finset.mem_range.2 (hlt x (hAF hx))
        · rw [Finset.card_image_of_injOn (fun x hx y hy he => hinj x hx y hy he), Finset.card_range]
      have := Finset.mem_range.2 hi
      rw [← himg] at this
      exact Finset.mem_image.1 this
    have hD : ∀ i, ∃ D : Set P, IsMaxChain (· ≤ ·) D ∧ {x | x ∈ F ∧ f x = i} ⊆ D := fun i =>
      exists_maxChain_superset fun x hx y hy _ => hch x hx.1 y hy.1 (hx.2.trans hy.2.symm)
    choose D hDm hDs using hD
    refine ⟨Sum.elim (fun x => decide (x ∈ A)) (fun K => decide (∃ i < A.card, K = D i)),
      ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      simp only [Sum.elim_inl, decide_eq_true_eq] at hx hy
      exact hA hx hy
    · intro x hxQ hxt
      have hxF := (hF x).2 ⟨hxt, hxQ⟩
      refine ⟨D (f x), ⟨hDm _, hDs _ ⟨hxF, rfl⟩⟩, ?_⟩
      simp only [Sum.elim_inr, decide_eq_true_eq]
      exact ⟨f x, hlt x hxF, rfl⟩
    · intro x hx
      simp only [Sum.elim_inl, decide_eq_true_eq] at hx
      have key : ∀ K ∈ maxChains x, Sum.elim (fun x => decide (x ∈ A))
          (fun K => decide (∃ i < A.card, K = D i)) (.inr K) = true → K = D (f x) := by
        intro K hK hKt
        simp only [Sum.elim_inr, decide_eq_true_eq] at hKt
        obtain ⟨i, hi, rfl⟩ := hKt
        obtain ⟨a, haA, rfl⟩ := hsurj i hi
        have haD := hDs (f a) ⟨hAF haA, rfl⟩
        have : x = a := by
          by_contra hne
          rcases (hDm (f a)).1.total hK.2 haD with q | q
          · exact hA hx haA hne q
          · exact hA haA hx (Ne.symm hne) q
        rw [this]
      intro K hK K' hK' h1 h2
      rw [key K hK h1, key K' hK' h2]
    · intro K hK
      simp only [Sum.elim_inr, decide_eq_true_eq] at hK
      obtain ⟨i, hi, rfl⟩ := hK
      obtain ⟨a, haA, rfl⟩ := hsurj i hi
      refine ⟨a, ((hF a).1 (hAF haA)).2, hDs _ ⟨hAF haA, rfl⟩, ?_⟩
      simpa using haA
  choose g hg1 hg2 hg3 hg4 using hfin
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (β := fun _ => Bool) g
  let A : Set P := {x | x ∈ Q ∧ χ (.inl x) = true}
  let 𝒟 : Set (Set P) := {D | IsMaxChain (· ≤ ·) D ∧ χ (.inr D) = true}
  have a1 : IsAntichain (· ≤ ·) A := by
    intro x hx y hy hxy
    obtain ⟨t, -, ht⟩ := hχ {.inl x, .inl y}
    refine hg1 t x y ?_ ?_ hxy
    · rw [← ht _ (by simp), hx.2]
    · rw [← ht _ (by simp), hy.2]
  have a2 : ∀ x ∈ Q, ∃ D ∈ 𝒟, x ∈ D := by
    intro x hx
    obtain ⟨t, hst, ht⟩ := hχ (insert (.inl x) ((h x).toFinset.image .inr))
    obtain ⟨D, hD, hDt⟩ := hg2 t x hx (hst (Finset.mem_insert_self _ _))
    refine ⟨D, ⟨hD.1, ?_⟩, hD.2⟩
    rw [ht _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((h x).mem_toFinset.2 hD))), hDt]
  have a3 : ∀ x ∈ A, ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, x ∈ D → x ∈ D' → D = D' := by
    intro x hx D hD D' hD' h1 h2
    obtain ⟨t, -, ht⟩ := hχ {.inl x, .inr D, .inr D'}
    refine hg3 t x ?_ D ⟨hD.1, h1⟩ D' ⟨hD'.1, h2⟩ ?_ ?_
    · rw [← ht _ (by simp), hx.2]
    · rw [← ht _ (by simp), hD.2]
    · rw [← ht _ (by simp), hD'.2]
  have a4 : ∀ D ∈ 𝒟, ∃ a ∈ A, a ∈ D := by
    intro D hD
    obtain ⟨t, -, ht⟩ := hχ (insert (.inr D) ((hQC D hD.1).toFinset.image .inl))
    obtain ⟨a, haQ, haD, hat⟩ := hg4 t D (by rw [← ht _ (Finset.mem_insert_self _ _), hD.2])
    refine ⟨a, ⟨haQ, ?_⟩, haD⟩
    rw [ht _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      ((hQC D hD.1).mem_toFinset.2 ⟨haQ, haD⟩))), hat]
  have hcov : ∀ x : P, ∃ D ∈ 𝒟, x ∈ D := by
    intro x
    obtain ⟨y, hyQ, hyx⟩ := hQex x
    obtain ⟨D, hD, hyD⟩ := a2 y hyQ
    exact ⟨D, hD, (hyx ⟨hD.1, hyD⟩).2⟩
  choose c hc hxc using hcov
  have hca : ∀ D ∈ 𝒟, ∀ a ∈ A, a ∈ D → c a = D := fun D hD a ha haD =>
    a3 a ha _ (hc a) _ hD (hxc a) haD
  refine ⟨A, {K | ∃ D ∈ 𝒟, K = {x | c x = D}}, a1, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro K ⟨D, hD, rfl⟩ x hx y hy hxy
    have hx : c x = D := hx
    have hy : c y = D := hy
    exact hD.1.1 (hx ▸ hxc x) (hy ▸ hxc y) hxy
  · rintro ⟨D, hD, he⟩
    obtain ⟨a, ha, haD⟩ := a4 D hD
    have : a ∈ (∅ : Set P) := he ▸ hca D hD a ha haD
    exact this
  · intro x
    refine ⟨{y | c y = c x}, ⟨⟨_, hc x, rfl⟩, rfl⟩, ?_⟩
    rintro K ⟨⟨D, hD, rfl⟩, hx⟩
    have hx : c x = D := hx
    rw [hx]
  · rintro K ⟨D, hD, rfl⟩
    obtain ⟨a, ha, haD⟩ := a4 D hD
    refine ⟨a, ⟨hca D hD a ha haD, ha⟩, ?_⟩
    rintro b ⟨hb, hbA⟩
    have hb : c b = D := hb
    by_contra hne
    rcases hD.1.1.total (hb ▸ hxc b) haD with q | q
    · exact a1 hbA ha hne q
    · exact a1 ha hbA (Ne.symm hne) q

end KonigSpecialCases
