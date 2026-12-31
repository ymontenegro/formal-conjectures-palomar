/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import GaboriauLyons.Steps

@[expose] public section

/-!
# Reduced words act without fixed points

If `U` crosses at each point a bridge of its own and `T` is aperiodic, every nontrivial reduced word
in `T` and `U` moves every point. This part is pointwise and uses no measure.
-/

open Set Relation

namespace GaboriauLyons

variable {Γ X C : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]
  {T : X ≃ᵐ X} {E : C → Set X} {γ : C → Γ}

lemma Link.symm' {c : C} {x u v : X} (h : Link T E γ c x u v) : Link T E γ c x v u :=
  EqvGen.symm _ _ h

lemma Link.trans' {c : C} {x u v w : X} (h : Link T E γ c x u v) (h' : Link T E γ c x v w) :
    Link T E γ c x u w := EqvGen.trans _ _ _ h h'

/-- Points of the same `T`-orbit are linked without using any edge. -/
lemma link_zpow (c : C) (x u : X) (k : ℤ) :
    Link T E γ c x u (((T.toEquiv : Equiv.Perm X) ^ k) u) := by
  induction k using Int.induction_on with
  | zero => exact EqvGen.refl _
  | succ n ih =>
    refine ih.trans' (EqvGen.rel _ _ (Or.inl ?_))
    rw [add_comm, zpow_add, zpow_one]; rfl
  | pred n ih =>
    refine ih.trans' (EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inl ?_)))
    have : ((T.toEquiv : Equiv.Perm X) ^ (-(n : ℤ))) =
        T.toEquiv * (T.toEquiv : Equiv.Perm X) ^ (-(n : ℤ) - 1) := by
      rw [← zpow_one_add]; congr 1; ring
    rw [this]; rfl

lemma link_edge {c c' : C} {x x' : X} (h : x' ∈ E c') (hne : (c', x') ≠ (c, x)) :
    Link T E γ c x x' (γ c' • x') := EqvGen.rel _ _ (Or.inr ⟨c', h, rfl, hne⟩)

/-- Separation step: if `e₀` separates `y` from `z`, `z` is an end of `e₀` and `q` is on the side of
`z`, then a path from `y` to `q` that avoids `e` gives one from `z` to `q` that avoids `e`. -/
lemma sep_step {c₀ c : C} {x₀ x y z q : X}
    (hsep : ¬ Link T E γ c₀ x₀ y z) (hz : Link T E γ c₀ x₀ z q)
    (hend : Link T E γ c x z x₀ ∨ Link T E γ c x z (γ c₀ • x₀))
    (h : Link T E γ c x y q) : Link T E γ c x z q := by
  have key : ∀ u v, Link T E γ c x u v →
      ((¬ Link T E γ c₀ x₀ z u ∨ Link T E γ c x z u) ↔
        (¬ Link T E γ c₀ x₀ z v ∨ Link T E γ c x z v)) := by
    intro u v huv
    induction huv with
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v hr =>
      have hL : Link T E γ c x u v := EqvGen.rel _ _ hr
      have h2 : Link T E γ c x z u ↔ Link T E γ c x z v :=
        ⟨fun h => h.trans' hL, fun h => h.trans' hL.symm'⟩
      by_cases h0 : Link T E γ c₀ x₀ u v
      · have h1 : Link T E γ c₀ x₀ z u ↔ Link T E γ c₀ x₀ z v :=
          ⟨fun h => h.trans' h0, fun h => h.trans' h0.symm'⟩
        rw [h1, h2]
      · have : Link T E γ c x z u := by
          rcases hr with rfl | ⟨i, hi, rfl, hne⟩
          · exact absurd (link_zpow c₀ x₀ u 1) h0
          · by_cases he : (i, u) = (c₀, x₀)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
              exact hend.elim id fun h => h2.2 h
            · exact absurd (link_edge hi he) h0
        exact iff_of_true (Or.inr this) (Or.inr (h2.1 this))
  exact ((key y q h).1 (Or.inl fun h => hsep h.symm')).resolve_left (not_not.2 hz)

section word

variable (T) (U : Equiv.Perm X)

/-- The generators: `0 ↦ T`, `1 ↦ U`. -/
def gen : Fin 2 → Equiv.Perm X := ![T.toEquiv, U]

/-- The effect of a list of letters. The first letter is the last one to be applied. -/
def ev : List (Fin 2 × Bool) → X → X
  | [] => id
  | l :: L => fun y => (if l.2 then gen T U l.1 else (gen T U l.1)⁻¹) (ev L y)

lemma ev_eq (L : List (Fin 2 × Bool)) (y : X) :
    FreeGroup.lift (gen T U) (FreeGroup.mk L) y = ev T U L y := by
  induction L with
  | nil => simp [ev]
  | cons l L ih =>
    rw [FreeGroup.lift_mk] at ih ⊢
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, ev]
    rcases l with ⟨i, _ | _⟩ <;> simp

/-- The sign of a letter. -/
def sg (ε : Bool) : ℤ := if ε then 1 else -1

/-- The final exponent of `T` is compatible with the last letter applied. -/
def HeadOK (L : List (Fin 2 × Bool)) (n : ℤ) : Prop :=
  (L = [] → n = 0) ∧ (∀ ε L', L = (0, ε) :: L' → 0 < sg ε * n) ∧
    (∀ ε L', L = (1, ε) :: L' → n = 0)

/-- A word in `T` and `U` that fixes a point of `X₀` is trivial, if the edges `a y` are distinct
bridges. -/
theorem word_eq_one_of_bridges {X₀ : Set X} (a : X → C × X)
    (hT : ∀ y ∈ X₀, T y ∈ X₀) (hT' : ∀ y ∈ X₀, T.symm y ∈ X₀)
    (hU : ∀ y ∈ X₀, U y ∈ X₀) (hU' : ∀ y ∈ X₀, U⁻¹ y ∈ X₀)
    (hap : ∀ y ∈ X₀, ∀ n : ℤ, ((T.toEquiv : Equiv.Perm X) ^ n) y = y → n = 0)
    (hinj : ∀ y ∈ X₀, ∀ y' ∈ X₀, a y = a y' → y = y')
    (hE : ∀ y ∈ X₀, (a y).2 ∈ E (a y).1)
    (hsrc : ∀ y ∈ X₀, ∃ k : ℤ, (a y).2 = ((T.toEquiv : Equiv.Perm X) ^ k) y)
    (htgt : ∀ y ∈ X₀, ∃ k : ℤ, γ (a y).1 • (a y).2 = ((T.toEquiv : Equiv.Perm X) ^ k) (U y))
    (hbr : ∀ y ∈ X₀, ¬ Link T E γ (a y).1 (a y).2 (a y).2 (γ (a y).1 • (a y).2))
    {y : X} (hy : y ∈ X₀) (w : FreeGroup (Fin 2)) (hw : FreeGroup.lift (gen T U) w y = y) :
    w = 1 := by
  classical
  set P : Equiv.Perm X := T.toEquiv with hP
  have src : ∀ y ∈ X₀, ∀ c x, Link T E γ c x y (a y).2 := fun y hy c x => by
    obtain ⟨k, hk⟩ := hsrc y hy; rw [hk]; exact link_zpow c x y k
  have tgt : ∀ y ∈ X₀, ∀ c x, Link T E γ c x (U y) (γ (a y).1 • (a y).2) := fun y hy c x => by
    obtain ⟨k, hk⟩ := htgt y hy; rw [hk]; exact link_zpow c x _ k
  -- a crossing separates its two ends
  have cross : ∀ y ∈ X₀, ¬ Link T E γ (a y).1 (a y).2 y (U y) := fun y hy h =>
    hbr y hy (((src y hy _ _).symm'.trans' h).trans' (tgt y hy _ _))
  -- another edge does not separate the ends of a crossing
  have pass : ∀ y ∈ X₀, ∀ c x, a y ≠ (c, x) → Link T E γ c x y (U y) := fun y hy c x hne =>
    ((src y hy c x).trans' (link_edge (hE y hy) hne)).trans' (tgt y hy c x).symm'
  have main : ∀ L : List (Fin 2 × Bool), FreeGroup.IsReduced L →
      ev T U L y ∈ X₀ ∧ ∃ n : ℤ, HeadOK L n ∧
      ((ev T U L y = (P ^ n) y ∧ ∀ l ∈ L, l.1 = 0) ∨
       ∃ (δ : Bool) (z : X), z ∈ X₀ ∧ ev T U L y = (P ^ n) z ∧
        (L ≠ [] ∧ ∀ ε L', L = (1, ε) :: L' → ε = δ) ∧
        ¬ Link T E γ (a (if δ then U⁻¹ z else z)).1 (a (if δ then U⁻¹ z else z)).2 y z) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨hy, 0, ⟨by simp, by simp, by simp⟩, Or.inl ⟨by simp [ev], by simp⟩⟩
    | cons l L ih =>
      intro hred
      obtain ⟨hmem, n, ⟨hh1, hh2, hh3⟩, hcase⟩ := ih (List.IsChain.tail hred)
      have hchain : ∀ l' L', L = l' :: L' → l.1 = l'.1 → l.2 = l'.2 := by
        rintro l' L' rfl; exact (List.isChain_cons_cons.1 hred).1
      obtain ⟨i, ε⟩ := l
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · -- the letter `T`
        have hev : ev T U ((0, ε) :: L) y = (P ^ sg ε) (ev T U L y) := by
          cases ε <;> simp [ev, gen, sg, hP]
        have hmem' : ev T U ((0, ε) :: L) y ∈ X₀ := by
          cases ε
          · exact hT' _ hmem
          · exact hT _ hmem
        have hn : 0 ≤ sg ε * n := by
          match L, hh1, hh2, hh3, hchain with
          | [], h1, _, _, _ => rw [h1 rfl]; simp
          | (0, ε') :: L', _, h2, _, hc =>
            obtain rfl : ε = ε' := hc _ _ rfl rfl
            exact (h2 _ _ rfl).le
          | (1, ε') :: L', _, _, h3, _ => rw [h3 _ _ rfl]; simp
        have hss : sg ε * sg ε = 1 := by cases ε <;> simp [sg]
        refine ⟨hmem', sg ε + n, ⟨by simp, ?_, by simp⟩, ?_⟩
        · intro ε' L' h
          obtain rfl : ε = ε' := by simpa using (List.cons.inj h).1
          rw [mul_add, hss]; omega
        · rcases hcase with ⟨h, h'⟩ | ⟨δ, z, hz, h, ⟨-, h1⟩, h2⟩
          · refine Or.inl ⟨by rw [hev, h, zpow_add]; rfl, ?_⟩
            simpa using h'
          · exact Or.inr ⟨δ, z, hz, by rw [hev, h, zpow_add]; rfl, ⟨by simp, by simp⟩, h2⟩
      · -- the letter `U`
        set p := ev T U L y with hp
        -- `r` is the origin, with respect to `U`, of the new crossing
        set q := ev T U ((1, ε) :: L) y with hq
        have hqU : q = if ε then U p else U⁻¹ p := by cases ε <;> rfl
        have hmem' : q ∈ X₀ := by
          rw [hqU]; cases ε
          · exact hU' _ hmem
          · exact hU _ hmem
        set r := if ε then U⁻¹ q else q with hr
        have hr0 : r ∈ X₀ := by
          rw [hr]; cases ε
          · exact hmem'
          · exact hU' _ hmem'
        have hrp : (ε = true ∧ p = r ∧ q = U r) ∨ (ε = false ∧ p = U r ∧ q = r) := by
          rw [hr, hqU]; cases ε <;> simp
        -- the crossing separates `p` from `q`
        have hsepr : ¬ Link T E γ (a r).1 (a r).2 p q := by
          rcases hrp with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
          · exact cross r hr0
          · exact fun h => cross r hr0 h.symm'
        refine ⟨hmem', 0, ⟨by simp, by simp, by simp⟩, Or.inr ⟨ε, q, hmem', by simp,
          ⟨by simp, ?_⟩, ?_⟩⟩
        · intro ε' L' h
          simpa using (List.cons.inj h).1.symm
        change ¬ Link T E γ (a r).1 (a r).2 y q
        intro hlink
        rcases hcase with ⟨h, -⟩ | ⟨δ, z, hz, h, ⟨hne, hhd⟩, hsep⟩
        · refine hsepr (Link.trans' ?_ hlink)
          rw [h]; exact (link_zpow _ _ _ _).symm'
        · set r₀ := if δ then U⁻¹ z else z with hr₀
          have hr00 : r₀ ∈ X₀ := by
            rw [hr₀]; cases δ
            · exact hz
            · exact hU' _ hz
          have hrz : (δ = true ∧ z = U r₀) ∨ (δ = false ∧ z = r₀) := by
            rw [hr₀]; cases δ <;> simp
          have hzp : ∀ c x, Link T E γ c x z p := fun c x => by rw [h]; exact link_zpow _ _ _ _
          by_cases he : a r = a r₀
          · have hrr : r = r₀ := hinj _ hr0 _ hr00 he
            -- same direction: not a bridge; opposite direction: the word is not reduced
            have hopp : p = z → δ = !ε → False := by
              intro hpz hδ
              have hn0 : n = 0 := hap z hz n (by rw [← h, hpz])
              match L, hne, hh2, hhd, hchain with
              | [], hne, _, _, _ => exact hne rfl
              | (0, ε') :: L', _, h2, _, _ => have := h2 _ _ rfl; rw [hn0] at this; simp at this
              | (1, ε') :: L', _, _, h3, hc =>
                have e1 := h3 _ _ rfl
                have e2 : ε = ε' := hc _ _ rfl rfl
                rw [← e2, hδ] at e1; cases ε <;> simp at e1
            rcases hrp with ⟨hε, h1, h2⟩ | ⟨hε, h1, h2⟩ <;> rcases hrz with ⟨hδ, h3⟩ | ⟨hδ, h3⟩
            · refine cross r hr0 ?_
              have := (hzp (a r).1 (a r).2).symm'
              rwa [h1, h3, ← hrr] at this
            · exact hopp (by rw [h1, h3, hrr]) (by rw [hε, hδ]; rfl)
            · exact hopp (by rw [h1, h3, hrr]) (by rw [hε, hδ]; rfl)
            · refine cross r hr0 ?_
              have := hzp (a r).1 (a r).2
              rwa [h1, h3, ← hrr] at this
          · refine hsepr ((hzp _ _).symm'.trans' (sep_step hsep ?_ ?_ hlink))
            · refine (hzp _ _).trans' ?_
              have := pass r hr0 (a r₀).1 (a r₀).2 he
              rcases hrp with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
              · exact this
              · exact this.symm'
            · rcases hrz with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rw [h3]
              · exact Or.inr (tgt _ hr00 _ _)
              · exact Or.inl (src _ hr00 _ _)
  obtain ⟨-, n, ⟨-, hh2, hh3⟩, hcase⟩ := main w.toWord FreeGroup.isReduced_toWord
  have hfix : ev T U w.toWord y = y := by rw [← ev_eq, FreeGroup.mk_toWord, hw]
  rw [hfix] at hcase
  rcases hcase with ⟨h, h'⟩ | ⟨δ, z, -, h, -, hsep⟩
  · have hn : n = 0 := hap y hy n h.symm
    rw [← FreeGroup.toWord_eq_nil_iff]
    match hL : w.toWord with
    | [] => rfl
    | (0, ε) :: L' => have := hh2 _ _ hL; rw [hn] at this; simp at this
    | (1, ε) :: L' => have := h' (1, ε) (by rw [hL]; simp); simp at this
  · refine absurd ?_ hsep
    conv => enter [6]; rw [h]
    exact (link_zpow _ _ _ _).symm'

end word
end GaboriauLyons
