/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigCases.Windows

/-!
# The substitution lemma

A nonprincipal ultrafilter on the natural numbers plays the role of Ramsey's theorem for pairs.
-/

@[expose] public section

universe u

open Filter

namespace KonigSpecialCases

variable {P : Type u}

/-- A homogeneous sequence for a relation, obtained from an ultrafilter. -/
theorem exists_homogeneous (𝒰 : Ultrafilter ℕ) (p : ℕ → Prop) (r : ℕ → ℕ → Prop)
    (hp : ∀ᶠ n in 𝒰, p n)
    (hr : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, r n m) :
    ∃ f : ℕ → ℕ, (∀ n, p (f n)) ∧ ∀ i j, i < j → r (f i) (f j) := by
  obtain ⟨f, hf, hf'⟩ := exists_seq_of_forall_finset_exists
    (fun n => p n ∧ ∀ᶠ m in 𝒰, r n m) r (fun s hs => by
      have h : ∀ᶠ m in 𝒰, ∀ x ∈ s, r x m :=
        (Filter.eventually_all_finset s).2 fun x hx => (hs x hx).2
      obtain ⟨y, h1, h2, h3⟩ := (hp.and (hr.and h)).exists
      exact ⟨y, ⟨h1, h2⟩, h3⟩)
  exact ⟨f, fun n => (hf n).1, hf'⟩

/-- No sequence is increasing along the ultrafilter inside a set with bounded chains. -/
theorem no_increasing [PartialOrder P] (𝒰 : Ultrafilter ℕ) {S : Set P} (hS : BddChains S)
    (u : ℕ → P)
    (hu : ∀ᶠ n in 𝒰, u n ∈ S) (hlt : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, u n < u m) : False := by
  obtain ⟨f, hf, hf'⟩ := exists_homogeneous 𝒰 _ _ hu hlt
  exact not_bddChains_seq hS (fun n => u (f n)) hf hf'

theorem no_decreasing [i : PartialOrder P] (𝒰 : Ultrafilter ℕ) {S : Set P} (hS : BddChains S)
    (u : ℕ → P)
    (hu : ∀ᶠ n in 𝒰, u n ∈ S) (hlt : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, u m < u n) : False :=
  @no_increasing P (inv i) 𝒰 S (bddChains_inv hS) u hu hlt

/-- The core of the substitution lemma: `u n` cannot fail to be below `v m` for most pairs. -/
theorem substitution_core [PartialOrder P] (h1 : H1 P) (h2 : H2 P) (𝒰 : Ultrafilter ℕ) (u v : ℕ → P)
    (huv : ∀ᶠ n in 𝒰, u n < v n) (hu : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, Inc (u n) (u m))
    (hn : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, ¬ u n < v m) : False := by
  have hinc : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, Inc (u n) (v m) := by
    filter_upwards [hu, hn] with n h h'
    filter_upwards [h, h', huv] with m k k' l
    have hge : ¬ v m ≤ u n := fun q => k.2 (l.le.trans q)
    exact ⟨fun q => k' (lt_of_le_not_ge q hge), hge⟩
  have tri : ∀ᶠ n in 𝒰, (∀ᶠ m in 𝒰, v n ≤ v m) ∨ (∀ᶠ m in 𝒰, v m < v n) ∨
      ∀ᶠ m in 𝒰, Inc (v n) (v m) := by
    refine Eventually.of_forall fun n => ?_
    rw [← Ultrafilter.eventually_or, ← Ultrafilter.eventually_or]
    refine Eventually.of_forall fun m => ?_
    by_cases a : v n ≤ v m
    · exact Or.inl a
    · by_cases b : v m ≤ v n
      · exact Or.inr (Or.inl (lt_of_le_not_ge b a))
      · exact Or.inr (Or.inr ⟨a, b⟩)
  rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or] at tri
  rcases tri with h | h | h
  · obtain ⟨n, a, b, c⟩ := (huv.and (hinc.and h)).exists
    obtain ⟨m, b, c⟩ := (b.and c).exists
    exact b.1 (a.le.trans c)
  · obtain ⟨n, a⟩ := hinc.exists
    exact no_decreasing 𝒰 (h1 (u n)) v (a.mono fun m hm => ⟨hm.2, hm.1⟩) h
  · obtain ⟨f, hf, hf'⟩ := exists_homogeneous 𝒰 _ (fun n m => Inc (u n) (u m) ∧ Inc (u n) (v m) ∧
      Inc (v n) (v m)) huv (by
        filter_upwards [hu, hinc, h] with n a b c
        filter_upwards [a, b, c] with m a b c using ⟨a, b, c⟩)
    refine h2 ⟨fun n => u (f n), fun n => v (f n), fun i j hij => ?_, fun i j hij => ?_, hf,
      fun n m hnm => (hf' n m hnm).2.1⟩
    · rcases Nat.lt_or_gt_of_ne hij with q | q
      · exact (hf' _ _ q).1.1
      · exact (hf' _ _ q).1.2
    · rcases Nat.lt_or_gt_of_ne hij with q | q
      · exact (hf' _ _ q).2.2.1
      · exact (hf' _ _ q).2.2.2

/-- A nonempty finite chain has a least element. -/
theorem exists_least [PartialOrder P] (s : Finset P) (hs : s.Nonempty)
    (hc : IsChain (· ≤ ·) (s : Set P)) : ∃ a ∈ s, ∀ b ∈ s, a ≤ b := by
  obtain ⟨a, ha, hmin⟩ := s.exists_minimal hs
  refine ⟨a, ha, fun b hb => ?_⟩
  rcases hc.total ha hb with h | h
  · exact h
  · exact hmin hb h

/-- The upper half of the substitution: most `u n` are below everything above `u m` in `E m`. -/
theorem substitution_upper [PartialOrder P] (h1 : H1 P) (h2 : H2 P) (𝒰 : Ultrafilter ℕ) (u : ℕ → P)
    (E : ℕ → Finset P) (hE : ∀ᶠ m in 𝒰, IsChain (· ≤ ·) (E m : Set P))
    (hu : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, Inc (u n) (u m)) :
    ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, ∀ e ∈ E m, u m < e → u n < e := by
  classical
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hcon : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, ∃ e ∈ E m, u m < e ∧ ¬ u n < e := by
    filter_upwards [hcon] with n hn
    rw [← Ultrafilter.eventually_not] at hn
    filter_upwards [hn] with m hm
    push Not at hm
    exact hm
  have hv : ∀ m, ∃ v, IsChain (· ≤ ·) (E m : Set P) → (∃ e ∈ E m, u m < e) →
      u m < v ∧ ∀ e ∈ E m, u m < e → v ≤ e := by
    intro m
    by_cases h : IsChain (· ≤ ·) (E m : Set P) ∧ ∃ e ∈ E m, u m < e
    · obtain ⟨hc, e, he, hue⟩ := h
      obtain ⟨a, ha, hmin⟩ := exists_least ((E m).filter (u m < ·)) ⟨e, by simp [he, hue]⟩
        (hc.mono fun x hx => (Finset.mem_filter.1 hx).1)
      exact ⟨a, fun _ _ => ⟨(Finset.mem_filter.1 ha).2, fun b hb hub =>
        hmin b (Finset.mem_filter.2 ⟨hb, hub⟩)⟩⟩
    · exact ⟨u m, fun a b => absurd ⟨a, b⟩ h⟩
  choose v hv using hv
  have hex : ∀ᶠ m in 𝒰, ∃ e ∈ E m, u m < e := by
    obtain ⟨n, hn⟩ := hcon.exists
    exact hn.mono fun m ⟨e, he, h, _⟩ => ⟨e, he, h⟩
  refine substitution_core h1 h2 𝒰 u v ?_ hu ?_
  · filter_upwards [hE, hex] with m a b using (hv m a b).1
  · filter_upwards [hcon] with n hn
    filter_upwards [hn, hE] with m ⟨e, he, hue, hne⟩ hc hlt
    exact hne (hlt.trans_le ((hv m hc ⟨e, he, hue⟩).2 e he hue))

/-- The substitution lemma: one element `p` can replace `u m` in `E m` for most `m`. -/
theorem substitution [i : PartialOrder P] (h1 : H1 P) (h2 : H2 P) (h2' : H2' P)
    {W : ℕ → Set P} (hW : IsWindow W) (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u : ℕ → P)
    (E : ℕ → Finset P) (hE : ∀ᶠ m in 𝒰, IsChain (· ≤ ·) (E m : Set P))
    (hu : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, ¬ u n < u m) (hu' : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, ¬ u m < u n) :
    ∃ p, ∀ᶠ m in 𝒰, p ∈ W m ∧ ∀ e ∈ E m, (u m < e → p < e) ∧ (e < u m → e < p) := by
  have hor : ∀ᶠ n in 𝒰, (∀ᶠ m in 𝒰, u n = u m) ∨ ∀ᶠ m in 𝒰, Inc (u n) (u m) := by
    filter_upwards [hu, hu'] with n a b
    rw [← Ultrafilter.eventually_or]
    filter_upwards [a, b] with m a b
    by_cases h : u n = u m
    · exact Or.inl h
    · exact Or.inr ⟨fun q => a (lt_of_le_of_ne q h), fun q => b (lt_of_le_of_ne q (Ne.symm h))⟩
  rw [Ultrafilter.eventually_or] at hor
  rcases hor with h | h
  · obtain ⟨n, hn⟩ := h.exists
    refine ⟨u n, ?_⟩
    filter_upwards [hn, h𝒰 (hW.2.1 (u n))] with m a b
    exact ⟨b, fun e _ => ⟨fun q => a ▸ q, fun q => a ▸ q⟩⟩
  · have a := substitution_upper h1 h2 𝒰 u E hE h
    have b : ∀ᶠ n in 𝒰, ∀ᶠ m in 𝒰, ∀ e ∈ E m, e < u m → e < u n :=
      @substitution_upper P (inv i) (h1_inv h1) (h2_inv h2') 𝒰 u E
          (hE.mono fun m hm => chain_inv hm)
        (h.mono fun n hn => hn.mono fun m hm => ⟨hm.2, hm.1⟩)
    obtain ⟨n, a, b⟩ := (a.and b).exists
    refine ⟨u n, ?_⟩
    filter_upwards [a, b, h𝒰 (hW.2.1 (u n))] with m a b c
    exact ⟨c, fun e he => ⟨a e he, b e he⟩⟩

end KonigSpecialCases
