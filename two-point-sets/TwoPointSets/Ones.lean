/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import TwoPointSets.Sharpness

/-!
# Lines with one prescribed point

Corollaries 2 and 3 of Bagemihl and Erdős (1955). Some lines may have the cardinal `1`, if few of
them pass through each point.
-/

@[expose] public section

open Cardinal Set

universe u

namespace TwoPointSets.Proofs

section Abstract

variable {P Λ : Type u}

/-- A good point that also avoids the lines of cardinal `1` that already have a point. -/
def IsGoodOne (R : Λ → Set P) (κ : Λ → Cardinal.{u}) (S : Set P) (l : Λ) (p : P) : Prop :=
  IsGood R S l p ∧ ∀ m, m ≠ l → κ m = 1 → p ∈ R m → R m ∩ S = ∅

theorem exists_isGoodOne {R : Λ → Set P} {κ : Λ → Cardinal.{u}} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hR : ∀ l m, l ≠ m → (R l ∩ R m).Subsingleton) {S : Set P} (hS : #S < c)
    (hU : #{m | κ m = 1 ∧ (R m ∩ S).Nonempty} < c) {l : Λ} (hl : c ≤ #(R l)) :
    ∃ p, IsGoodOne R κ S l p := by
  let U : Set Λ := {m | κ m = 1 ∧ (R m ∩ S).Nonempty}
  let X : Set P := {p | p ∈ R l ∧ ∃ m ∈ U, m ≠ l ∧ p ∈ R m}
  have hX : #X ≤ #U := by
    have : ∀ x : X, ∃ m : U, (m : Λ) ≠ l ∧ (x : P) ∈ R m :=
      fun ⟨_, _, m, hm, h⟩ => ⟨⟨m, hm⟩, h⟩
    choose g hg hgx using this
    refine mk_le_of_injective (f := g) fun x y h => Subtype.ext ?_
    exact hR _ _ (hg x) ⟨hgx x, x.2.1⟩ ⟨h ▸ hgx y, y.2.1⟩
  obtain ⟨p, hpl, hpS, hp⟩ := exists_isGood (S := S ∪ X) hc hR
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hc hS (hX.trans_lt hU))) hl
  refine ⟨p, ⟨hpl, fun h => hpS (Or.inl h), fun m hm hpm =>
    (hp m hm hpm).anti (inter_subset_inter_right _ subset_union_left)⟩, fun m hm h1 hpm => ?_⟩
  by_contra hne
  exact hpS (Or.inr ⟨hpl, m, ⟨h1, ne_empty_iff_nonempty.1 hne⟩, hm, hpm⟩)

/-- Recursion with an arbitrary condition on the earlier points. -/
theorem exists_recursion_general {T : Type u} [LinearOrder T] [WellFoundedLT T] (A : Set P)
    (Q : Set P → T → P → Prop) :
    ∃ p : T → Option P, (∀ t x, p t = some x → Q (Earlier A p t) t x) ∧
      ∀ t, (∃ x, Q (Earlier A p t) t x) → ∃ x, p t = some x := by
  classical
  let step : Set P → T → Option P := fun S t => if h : ∃ x, Q S t x then some h.choose else none
  let p : T → Option P := (wellFounded_lt (α := T)).fix fun t ih =>
    step (A ∪ {x | ∃ s, ∃ h : s < t, ih s h = some x}) t
  have hp : ∀ t, p t = step (Earlier A p t) t := by
    intro t
    have := (wellFounded_lt (α := T)).fix_eq (fun t (ih : ∀ s, s < t → Option P) =>
      step (A ∪ {x | ∃ s, ∃ h : s < t, ih s h = some x}) t) t
    refine this.trans ?_
    simp only [Earlier, exists_prop]
    rfl
  refine ⟨p, fun t x hx => ?_, fun t h => ⟨h.choose, by rw [hp t]; simp only [step, dite_eq_left h]⟩⟩
  rw [hp t] at hx
  by_cases h : ∃ x, Q (Earlier A p t) t x
  · simp only [step, dite_eq_left h, Option.some.injEq] at hx
    exact hx ▸ h.choose_spec
  · simp only [step, dite_eq_right h, reduceCtorEq] at hx

/-- Extension with prescribed cardinals from `1` on, abstract form. -/
theorem extension_incidence_one (R : Λ → Set P) {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hΛ : #Λ ≤ c)
    (hRc : ∀ l, c ≤ #(R l)) (hR : ∀ l m, l ≠ m → (R l ∩ R m).Subsingleton)
    (κ : Λ → Cardinal.{u}) (hκ1 : ∀ l, 1 ≤ κ l) (hκc : ∀ l, κ l ≤ c)
    (hU : ∀ D : Set P, #D < c → #{m | κ m = 1 ∧ (R m ∩ D).Nonempty} < c)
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
  obtain ⟨p, hp1, hp2⟩ := exists_recursion_general A
    (fun S (t : T) x => #↥(R t.1 ∩ S) < κ t.1 ∧ IsGoodOne R κ S t.1 x)
  have hprev : ∀ t, #(Earlier A p t) < c := by
    intro t
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hc hA (lt_of_le_of_lt ?_ (hIio t)))
    have : ∀ x : {x | ∃ s < t, p s = some x}, ∃ s : Iio t, p s = some (x : P) :=
      fun ⟨x, s, hs, h⟩ => ⟨⟨s, hs⟩, h⟩
    choose g hg using this
    refine mk_le_of_injective (f := g) fun x y h => Subtype.ext (Option.some.inj ?_)
    rw [← hg x, ← hg y, h]
  have hp3 : ∀ t, #↥(R t.1 ∩ Earlier A p t) < κ t.1 → ∃ x, p t = some x := fun t h =>
    let ⟨x, hx⟩ := exists_isGoodOne hc hR (hprev t) (hU _ (hprev t)) (hRc t.1)
    hp2 t ⟨x, h, hx⟩
  have hinj : ∀ s t x, p s = some x → p t = some x → s = t := by
    have aux : ∀ s t x, p s = some x → p t = some x → ¬ s < t := fun s t x hs ht hst =>
      (hp1 t x ht).2.1.2.1 (Or.inr ⟨s, hst, hs⟩)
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
        rw [Nat.cast_succ, ← succ_natCast]; exact Order.succ_le_of_lt hlt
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
      · have hb := (hp1 t x ht).2
        have hs := hle.trans (mk_le_one_iff_set_subsingleton.2
          (hb.1.2.2 l (Ne.symm hl) (hF' hx).1))
        have h1 := hκ1 l
        rw [hn] at h1
        have hn1 : (n : Cardinal) = 1 := le_antisymm hs h1
        have h0 := hb.2 l (Ne.symm hl) (hn.trans hn1) (hF' hx).1
        rw [h0, mk_eq_zero, hn1] at hle
        exact absurd hle (not_le.2 one_pos)
    · let X : Set P := {x | x ∈ R l ∧ ∃ t, t.1 ≠ l ∧ p t = some x}
      have hX : X.Finite := by
        by_contra hX
        obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hX 3
        have hFA : ∃ x ∈ F, x ∉ A := by
          obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
          obtain ⟨-, t, -, ht⟩ := hF hx
          exact ⟨x, hx, fun h => (hp1 t x ht).2.1.2.1 (Or.inl h)⟩
        obtain ⟨x, hx, t, ht, hprevx⟩ := exists_last (A := A) (p := p)
          (fun x hx => Or.inr (let ⟨t, _, h⟩ := (hF hx).2; ⟨t, h⟩)) hFA
        obtain ⟨hxl, t', ht', hpt'⟩ := hF hx
        obtain rfl := hinj _ _ _ ht hpt'
        have hs := (hp1 t x ht).2.1.2.2 l (Ne.symm ht') hxl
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
        (f := fun i => (⟨g i, (hp1 _ _ (hg i)).2.1.1, Or.inr ⟨_, hg i⟩⟩ : ↥(R l ∩ M))) ?_
      intro i j hij
      have h : g i = g j := congrArg Subtype.val hij
      have := hinj _ _ _ (hg i) (h ▸ hg j)
      exact eq_of_heq (Sigma.mk.inj this).2
    rw [mk_out] at hle
    exact absurd hle (not_le.2 hlt)

end Abstract

/-- **Prescribed cardinals between `1` and `𝔠`.** For each point count the lines of cardinal `1` through
it. The sum of fewer than `𝔠` of these numbers must be less than `𝔠`. -/
theorem extension_prescribed_one (κ : AffineSubspace ℝ Plane → Cardinal.{0})
    (hκ1 : ∀ L, IsLine L → 1 ≤ κ L) (hκc : ∀ L, IsLine L → κ L ≤ 𝔠)
    (hU : ∀ D : Set Plane, #D < 𝔠 → Cardinal.sum (fun p : D =>
      #{L : AffineSubspace ℝ Plane // IsLine L ∧ κ L = 1 ∧ (p : Plane) ∈ L}) < 𝔠)
    (A : Set Plane) (hA : #A < 𝔠)
    (hAκ : ∀ L : AffineSubspace ℝ Plane, IsLine L → #↥((L : Set Plane) ∩ A) ≤ κ L) :
    ∃ M : Set Plane, A ⊆ M ∧ ∀ L : AffineSubspace ℝ Plane, IsLine L →
      #↥((L : Set Plane) ∩ M) = κ L := by
  have hP : #Plane ≤ 𝔠 := mk_plane_le.trans mk_real.le
  have hU' : ∀ D : Set Plane, #D < 𝔠 → #{L : {L : AffineSubspace ℝ Plane // IsLine L} |
      κ L.1 = 1 ∧ ((L.1 : Set Plane) ∩ D).Nonempty} < 𝔠 := by
    intro D hD
    refine lt_of_le_of_lt ?_ (hU D hD)
    rw [← mk_sigma]
    have : ∀ L : {L : {L : AffineSubspace ℝ Plane // IsLine L} |
        κ L.1 = 1 ∧ ((L.1 : Set Plane) ∩ D).Nonempty}, ∃ p : D, (p : Plane) ∈ L.1.1 :=
      fun ⟨_, _, p, hp, hpD⟩ => ⟨⟨p, hpD⟩, hp⟩
    choose g hg using this
    refine mk_le_of_injective (f := fun L => ⟨g L, ⟨L.1.1, L.1.2, L.2.1, hg L⟩⟩) fun L L' h => ?_
    have h2 := congrArg (fun z : Σ p : D,
      {L : AffineSubspace ℝ Plane // IsLine L ∧ κ L = 1 ∧ (p : Plane) ∈ L} => z.2.1) h
    exact Subtype.ext (Subtype.ext h2)
  obtain ⟨M, hAM, hM⟩ := extension_incidence_one (Λ := {L : AffineSubspace ℝ Plane // IsLine L})
    (fun L => (L.1 : Set Plane)) aleph0_le_continuum
    ((mk_lines_le (K := ℝ)).trans ((mul_le_mul' hP hP).trans continuum_mul_self.le))
    (fun L => mk_real.ge.trans (mk_le_mk_line L.2))
    (fun L M hLM p hp q hq => by
      by_contra hpq
      exact hLM (Subtype.ext (line_unique L.2 M.2 hpq hp.1 hq.1 hp.2 hq.2)))
    (fun L => κ L.1) (fun L => hκ1 _ L.2) (fun L => hκc _ L.2) hU' A hA
    (fun L => hAκ _ L.2)
  exact ⟨M, hAM, fun L hL => hM ⟨L, hL⟩⟩

/-- **A function with prescribed intersections.** Its graph meets each line `y = m x + b` in exactly the
prescribed number of points. -/
theorem exists_curve_prescribed (κ : ℝ → ℝ → Cardinal.{0}) (hκ2 : ∀ m b, 2 ≤ κ m b)
    (hκc : ∀ m b, κ m b ≤ 𝔠) :
    ∃ f : ℝ → ℝ, ∀ m b, #{x : ℝ | f x = m * x + b} = κ m b := by
  let R : ℝ ⊕ ℝ × ℝ → Set (ℝ × ℝ) :=
    Sum.elim (fun a => {p | p.1 = a}) (fun q => {p | p.2 = q.1 * p.1 + q.2})
  let κ' : ℝ ⊕ ℝ × ℝ → Cardinal.{0} := Sum.elim (fun _ => 1) (fun q => κ q.1 q.2)
  have hR : ∀ l m, l ≠ m → (R l ∩ R m).Subsingleton := by
    rintro (a | ⟨m, b⟩) (a' | ⟨m', b'⟩) hne ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h3, h4⟩ <;>
      simp only [R, Sum.elim_inl, Sum.elim_inr, mem_ofPred_eq] at h1 h2 h3 h4
    · exact absurd (congrArg Sum.inl (h1.symm.trans h2)) hne
    · subst h1 h3; rw [h2, h4]
    · subst h2 h4; rw [h1, h3]
    · have hmm : m ≠ m' := by
        rintro rfl
        exact hne (by rw [show b = b' by linarith])
      have hx : x = x' := by
        have : (m - m') * (x - x') = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) hmm
        · exact sub_eq_zero.1 h
      subst hx; rw [h1, h3]
  obtain ⟨M, -, hM⟩ := extension_incidence_one R (c := 𝔠) aleph0_le_continuum
    (by simp [mk_real]) (by
      rintro (a | ⟨m, b⟩)
      · rw [← mk_real]
        exact mk_le_of_injective (f := fun y : ℝ => (⟨(a, y), rfl⟩ : R (Sum.inl a)))
          fun y z h => congrArg (fun q => q.1.2) h
      · rw [← mk_real]
        exact mk_le_of_injective (f := fun x : ℝ => (⟨(x, m * x + b), rfl⟩ : R (Sum.inr (m, b))))
          fun y z h => congrArg (fun q => q.1.1) h)
    hR κ' (by
      rintro (a | ⟨m, b⟩)
      · exact le_rfl
      · exact (Cardinal.one_lt_two.le).trans (hκ2 m b)) (by
      rintro (a | ⟨m, b⟩)
      · exact one_lt_aleph0.le.trans aleph0_le_continuum
      · exact hκc m b) (by
      intro D hD
      refine lt_of_le_of_lt ?_ hD
      have : ∀ l : {l | κ' l = 1 ∧ (R l ∩ D).Nonempty}, ∃ p : D, l.1 = Sum.inl (p : ℝ × ℝ).1 := by
        rintro ⟨a | ⟨m, b⟩, h1, p, hp, hpD⟩
        · exact ⟨⟨p, hpD⟩, congrArg Sum.inl (show p.1 = a from hp).symm⟩
        · exact absurd (h1 ▸ hκ2 m b : (2 : Cardinal) ≤ 1) (not_le.2 Cardinal.one_lt_two)
      choose g hg using this
      exact mk_le_of_injective (f := g) fun l l' h => Subtype.ext (by rw [hg l, hg l', h]))
    ∅ (by simpa using continuum_pos) (by simp)
  have hf : ∀ a, ∃ y, ∀ z, (a, z) ∈ M ↔ z = y := by
    intro a
    obtain ⟨⟨a', y⟩, hy⟩ := mk_set_eq_one_iff.1 (hM (Sum.inl a))
    have hmem : ∀ q : ℝ × ℝ, q ∈ R (Sum.inl a) ∩ M ↔ q = (a', y) := fun q => by rw [hy]; rfl
    obtain rfl : a' = a := ((hmem _).2 rfl).1
    exact ⟨y, fun z => ⟨fun hz => congrArg Prod.snd ((hmem (a', z)).1 ⟨rfl, hz⟩),
      fun hz => hz ▸ ((hmem _).2 rfl).2⟩⟩
  choose f hf using hf
  refine ⟨f, fun m b => (Eq.trans ?_ (hM (Sum.inr (m, b))))⟩
  refine mk_congr ⟨fun x => ⟨(x, f x), x.2, (hf _ _).2 rfl⟩,
    fun q => ⟨q.1.1, ((hf _ _).1 q.2.2).symm.trans q.2.1⟩, fun x => rfl, ?_⟩
  rintro ⟨⟨x, y⟩, hxy, hM'⟩
  exact Subtype.ext (Prod.ext rfl ((hf _ _).1 hM').symm)

/-- There is a function `ℝ → ℝ` whose graph meets every nonvertical line in exactly two points. -/
theorem exists_curve_two : ∃ f : ℝ → ℝ, ∀ m b, {x : ℝ | f x = m * x + b}.encard = 2 := by
  obtain ⟨f, hf⟩ := exists_curve_prescribed (fun _ _ => 2) (fun _ _ => le_rfl)
    (fun _ _ => (ofNat_lt_aleph0 (n := 2)).le.trans aleph0_le_continuum)
  exact ⟨f, fun m b => toENat_eq_ofNat.2 (hf m b)⟩

/-- Why `extension_prescribed_one` counts all lines of cardinal `1` through each point. One can choose
a single line `S p` through each point `p`, the one with slope `p 0`, so that every nonvertical line
is chosen. No set then meets the chosen lines in one point and the other lines in two. -/
theorem fails_for_assigned_lines :
    ∃ S : Plane → AffineSubspace ℝ Plane, (∀ p, IsLine (S p) ∧ p ∈ S p) ∧
      ¬ ∃ M : Set Plane, ∀ L : AffineSubspace ℝ Plane, IsLine L →
        (L ∈ range S → ((L : Set Plane) ∩ M).encard = 1) ∧
        (L ∉ range S → ((L : Set Plane) ∩ M).encard = 2) := by
  have hv : ∀ m : ℝ, (!₂[1, m] : Plane) ≠ 0 := fun m h => by
    have := congrFun (congrArg WithLp.ofLp h) 0
    simp at this
  refine ⟨fun p => line p !₂[1, p 0],
    fun p => ⟨isLine_line _ (hv _), mem_line.2 ⟨0, by simp⟩⟩, ?_⟩
  rintro ⟨M, hM⟩
  have key : ∀ a : ℝ, ∃ q ∈ M, q 0 = a := by
    intro a
    have hout : line !₂[a, 0] !₂[0, 1] ∉ range fun p : Plane => line p !₂[1, p 0] := by
      rintro ⟨p, hp⟩
      have h1 : p ∈ line !₂[a, 0] !₂[0, 1] := hp ▸ mem_line.2 ⟨0, by simp⟩
      have h2 : p + !₂[1, p 0] ∈ line !₂[a, 0] !₂[0, 1] := hp ▸ mem_line.2 ⟨1, by simp⟩
      have h3 := abscissa_of_mem h1
      have h4 := abscissa_of_mem h2
      simp at h4
      linarith
    have h2 := (hM _ (isLine_line _ vertical_ne_zero)).2 hout
    obtain ⟨q, hq, hqM⟩ : ((line !₂[a, 0] !₂[0, 1] : Set Plane) ∩ M).Nonempty := by
      rw [← Set.encard_ne_zero, h2]; norm_num
    exact ⟨q, hqM, abscissa_of_mem hq⟩
  obtain ⟨a, ha, ha0⟩ := key 0
  obtain ⟨b, hb, hb0⟩ := key 1
  let m : ℝ := b 1 - a 1
  have hab : b - a = !₂[1, m] := by
    ext i; fin_cases i <;> simp [m, ha0, hb0]
  let p : Plane := a + m • !₂[1, m]
  have hp0 : p 0 = m := by simp [p, ha0]
  have h1 := (hM _ (isLine_line p (hv (p 0)))).1 ⟨p, rfl⟩
  have hne : a ≠ b := by rintro rfl; rw [ha0] at hb0; exact zero_ne_one hb0
  refine hne (Set.encard_le_one_iff.1 h1.le a b ⟨mem_line.2 ⟨-m, ?_⟩, ha⟩
    ⟨mem_line.2 ⟨1 - m, ?_⟩, hb⟩)
  · rw [hp0]; simp [p]
  · rw [hp0, sub_smul, one_smul]
    simp only [p]
    rw [← hab]; abel

end TwoPointSets.Proofs
