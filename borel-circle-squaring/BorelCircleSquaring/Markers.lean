/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Borel markers

Maximal discrete Borel marker sets on the torus (the case of Lemma A.1 used here) and marker sets
that approach every point infinitely often (Lemma A.2). In A.2 the limit point of the paper is
replaced by a pigeonhole argument at each scale, along infinitely many indices reserved for it.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
namespace MarksUnger

variable {d : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X]

/-- `g` has supremum norm at most `r`. -/
def Near (r : ℕ) (g : Fin d → ℤ) : Prop := ∀ j, |g j| ≤ r

lemma near_finite (r : ℕ) : {g : Fin d → ℤ | Near r g}.Finite := by
  refine (Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-(r:ℤ)) r).subset fun g hg j => ?_
  exact abs_le.mp (hg j)

/-- `C` is `r`-discrete. -/
def Discrete (d : ℕ) {X : Type*} [AddAction (Fin d → ℤ) X] (r : ℕ) (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ g : Fin d → ℤ, Near r g → g +ᵥ x ∈ C → g +ᵥ x = x

omit [MeasurableSpace X] in
lemma near_neg {r : ℕ} {g : Fin d → ℤ} (h : Near r g) : Near r (-g) := fun j => by
  simpa using h j

/-- Greedy step: a finite cover by discrete sets yields a maximal marker set. -/
theorem exists_maximal_of_cover (hact : ∀ g : Fin d → ℤ, Measurable fun x : X => g +ᵥ x) (r : ℕ)
    (L : List (Set X)) (hL : ∀ B ∈ L, MeasurableSet B ∧ Discrete d r B) :
    ∃ C : Set X, MeasurableSet C ∧ Discrete d r C ∧
      ∀ B ∈ L, ∀ x ∈ B, ∃ g : Fin d → ℤ, Near r g ∧ g +ᵥ x ∈ C := by
  induction L with
  | nil => exact ⟨∅, .empty, fun x hx => hx.elim, by simp⟩
  | cons B L ih =>
    obtain ⟨C, hC, hd, hc⟩ := ih fun B' h => hL B' (List.mem_cons_of_mem _ h)
    obtain ⟨hB, hBd⟩ := hL B List.mem_cons_self
    let N : Set X := ⋃ g ∈ {g : Fin d → ℤ | Near r g}, (fun x => g +ᵥ x) ⁻¹' C
    have hN : MeasurableSet N :=
      MeasurableSet.biUnion (near_finite r).countable fun g _ => hact g hC
    have mN : ∀ x, x ∈ N ↔ ∃ g : Fin d → ℤ, Near r g ∧ g +ᵥ x ∈ C := fun x => by simp [N]
    refine ⟨C ∪ (B \ N), hC.union (hB.diff hN), ?_, ?_⟩
    · rintro x (hx | hx) g hg (h | h)
      · exact hd x hx g hg h
      · exact absurd ((mN _).mpr ⟨-g, near_neg hg, by simpa using hx⟩) h.2
      · exact absurd ((mN _).mpr ⟨g, hg, h⟩) hx.2
      · exact hBd x hx.1 g hg h.1
    · intro B' hB' x hx
      rcases List.mem_cons.mp hB' with rfl | h
      · by_cases hxN : x ∈ N
        · obtain ⟨g, hg, h⟩ := (mN x).mp hxN
          exact ⟨g, hg, Or.inl h⟩
        · exact ⟨0, fun j => by simp, Or.inr (by simpa using ⟨hx, hxN⟩)⟩
      · obtain ⟨g, hg, h⟩ := hc B' h x hx
        exact ⟨g, hg, Or.inl h⟩

/-- A measurable selector depending only on which sets contain the point. -/
lemma exists_selector {Q : Type*} [Countable Q] [Nonempty Q] [MeasurableSpace Q] {B : Q → Set X}
    (hB : ∀ q, MeasurableSet (B q)) (hc : ∀ x, ∃ q, x ∈ B q) :
    ∃ s : X → Q, Measurable s ∧ (∀ x, x ∈ B (s x)) ∧
      ∀ x y, (∀ q, x ∈ B q ↔ y ∈ B q) → s x = s y := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat Q
  have hc' : ∀ x, ∃ n, x ∈ B (e n) := fun x => by
    obtain ⟨q, hq⟩ := hc x; obtain ⟨n, rfl⟩ := he q; exact ⟨n, hq⟩
  refine ⟨fun x => e (Nat.find (hc' x)), measurable_from_nat.comp (measurable_find hc' fun n =>
      hB _),
    fun x => Nat.find_spec (hc' x), fun x y h => ?_⟩
  exact congrArg e (Nat.find_congr' (h _))

/-- **Lemma A.2.** Given marker sets `C i` that cover at scale `r i`, there are invariant Borel
shifts `f i` such that, for every relative scale `1/M` and every `x`, infinitely many `i` have a
shifted marker `f i y + y` at distance at most `(2 r i)/M + 1` from `x`. -/
theorem exists_approx_markers (hact : ∀ g : Fin d → ℤ, Measurable fun x : X => g +ᵥ x)
    {r : ℕ → ℕ} (hr : ∀ i, 0 < r i) (hr' : Tendsto r atTop atTop) {C : ℕ → Set X}
    (hC : ∀ i, MeasurableSet (C i))
    (hcov : ∀ i x, ∃ g : Fin d → ℤ, Near (r i) g ∧ g +ᵥ x ∈ C i) :
    ∃ f : ℕ → X → (Fin d → ℤ), (∀ i, Measurable (f i)) ∧ (∀ i (g : Fin d → ℤ) x, f i (g +ᵥ x) =
        f i x) ∧
      ∀ x (M : ℕ), 0 < M → ∃ᶠ i in atTop, ∃ h : Fin d → ℤ, h +ᵥ x ∈ C i ∧
        ∀ j, (M:ℤ) * |h j + f i x j| ≤ 2 * r i + M := by
  classical
  -- the scale assigned to the index `i`
  let scaleOf : ℕ → ℕ := fun i => (Nat.unpair i).1
  have hinf : ∀ m, ∃ᶠ i in atTop, scaleOf i = m := fun m => by
    rw [frequently_atTop]
    exact fun a => ⟨Nat.pair m a, Nat.right_le_pair m a, by simp [scaleOf]⟩
  let P (m : ℕ) (q : Fin d → ℤ) (K i : ℕ) (x : X) : Prop :=
    scaleOf i = m ∧ ∃ h : Fin d → ℤ, h +ᵥ x ∈ C i ∧ ∀ j, |((m+1 : ℕ):ℤ) * h j - q j * r i| ≤ r i + K
  let B (m : ℕ) (q : Fin d → ℤ) : Set X := {x | ∃ K : ℕ, ∃ᶠ i in atTop, P m q K i x}
  have mP : ∀ m q K i, MeasurableSet {x | P m q K i x} := fun m q K i => by
    have : {x | P m q K i x} = ⋃ (h : Fin d → ℤ)
        (_ : scaleOf i = m ∧ ∀ j, |((m+1 : ℕ):ℤ) * h j - q j * r i| ≤ r i + K),
            (fun x => h +ᵥ x) ⁻¹' C i := by
      ext x; simp only [P, mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop]
      constructor
      · rintro ⟨a, h, b, c⟩; exact ⟨h, ⟨a, c⟩, b⟩
      · rintro ⟨h, ⟨a, c⟩, b⟩; exact ⟨a, h, b, c⟩
    rw [this]
    exact .iUnion fun h => .iUnion fun _ => hact h (hC i)
  have mB : ∀ m q, MeasurableSet (B m q) := fun m q => by
    have : B m q = ⋃ K : ℕ, ⋂ a : ℕ, ⋃ i : ℕ, ⋃ (_ : a ≤ i), {x | P m q K i x} := by
      ext x; simp only [B, mem_ofPred_eq, frequently_atTop, mem_iUnion, mem_iInter, exists_prop]
    rw [this]
    exact .iUnion fun K => .iInter fun a => .iUnion fun i => .iUnion fun _ => mP m q K i
  have cB : ∀ m x, ∃ q, x ∈ B m q := by
    intro m x
    -- pigeonhole in the finite box of values of `q`
    let F : Finset (Fin d → ℤ) := (near_finite (d := d) (m + 1)).toFinset
    have h1 : ∃ᶠ i in atTop, ∃ q ∈ F, P m q 0 i x := by
      refine (hinf m).mono fun i hi => ?_
      obtain ⟨h, hh, hx⟩ := hcov i x
      have hri : (0:ℤ) < r i := by exact_mod_cast hr i
      refine ⟨fun j => ((m+1 : ℕ):ℤ) * h j / r i, ?_, hi, h, hx, fun j => ?_⟩
      · simp only [F, Finite.mem_toFinset, mem_ofPred_eq]
        intro j
        have hb := abs_le.mp (hh j)
        rw [abs_le]
        constructor
        · rw [Int.le_ediv_iff_mul_le hri]; push_cast; nlinarith
        · refine Int.ediv_le_of_le_mul hri ?_; push_cast; nlinarith
      · have e1 := Int.emod_add_mul_ediv (((m+1 : ℕ):ℤ) * h j) (r i)
        have e2 := Int.emod_nonneg (((m+1 : ℕ):ℤ) * h j) hri.ne'
        have e3 := Int.emod_lt_of_pos (((m+1 : ℕ):ℤ) * h j) hri
        rw [abs_le]
        constructor <;> push_cast at * <;> nlinarith
    by_contra hn
    push Not at hn
    have h2 : ∀ q ∈ F, ∀ᶠ i in atTop, ¬ P m q 0 i x := fun q _ => by
      by_contra h
      exact hn q ⟨0, h⟩
    refine h1 ((F.eventually_all.mpr h2).mono ?_)
    rintro i hi ⟨q, hq, hP⟩
    exact hi q hq hP
  have iB : ∀ m q (g : Fin d → ℤ) x, x ∈ B m q → g +ᵥ x ∈ B m q := by
    rintro m q g x ⟨K, hK⟩
    let G : ℕ := ∑ j, (g j).natAbs
    have hG : ∀ j, |g j| ≤ G := fun j => by
      have := Finset.single_le_sum (f := fun j => (g j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    refine ⟨K + (m+1) * G, hK.mono fun i => ?_⟩
    rintro ⟨a, h, b, c⟩
    refine ⟨a, h - g, by simpa [vadd_vadd] using b, fun j => ?_⟩
    have e : ((m+1 : ℕ):ℤ) * (h - g) j - q j * r i =
        (((m+1 : ℕ):ℤ) * h j - q j * r i) - ((m+1 : ℕ):ℤ) * g j := by simp; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    have := mul_le_mul_of_nonneg_left (hG j) (Int.natCast_nonneg (m+1))
    have := c j
    push_cast at *; linarith
  choose s hs1 hs2 hs3 using fun m => exists_selector (mB m) (cB m)
  refine ⟨fun i x j => -(s (scaleOf i) x j * r i / ((scaleOf i + 1 : ℕ):ℤ)), fun i => ?_,
      fun i g x => ?_,
    fun x M hM => ?_⟩
  · exact (Measurable.of_discrete (f := fun q : Fin d → ℤ => fun j =>
      -(q j * r i / ((scaleOf i + 1 : ℕ):ℤ)))).comp (hs1 _)
  · have := hs3 (scaleOf i) (g +ᵥ x) x fun q =>
      ⟨fun h => by simpa using iB _ q (-g) _ h, iB _ q g x⟩
    simp only [this]
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    obtain ⟨K, hK⟩ := hs2 m x
    refine (hK.and_eventually (hr'.eventually_ge_atTop K)).mono ?_
    rintro i ⟨⟨a, h, b, c⟩, hKi⟩
    refine ⟨h, b, fun j => ?_⟩
    have hc := abs_le.mp (c j)
    have hM' : (0:ℤ) < ((m + 1 : ℕ):ℤ) := by exact_mod_cast hM
    have hK' : (K:ℤ) ≤ r i := by exact_mod_cast hKi
    simp only [a]
    set Q := s m x j * r i
    have e1 := Int.emod_add_mul_ediv Q ((m+1 : ℕ):ℤ)
    have e2 := Int.emod_nonneg Q hM'.ne'
    have e3 := Int.emod_lt_of_pos Q hM'
    rw [← Nat.abs_cast (m+1), ← abs_mul, Nat.abs_cast, abs_le]
    constructor <;> linarith

/-- **Lemma A.1 on a compact group** (in particular, the torus): every action by translations has
maximal `r`-discrete Borel marker sets. -/
theorem exists_maximal_markers {G : Type*} [NormedAddCommGroup G] [CompactSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [AddAction (Fin d → ℤ) G] (τ : (Fin d → ℤ) → G)
    (hτ : ∀ (g : Fin d → ℤ) (x : G), g +ᵥ x = x + τ g) (r : ℕ) :
    ∃ C : Set G, MeasurableSet C ∧ Discrete d r C ∧
      ∀ x, ∃ g : Fin d → ℤ, Near r g ∧ g +ᵥ x ∈ C := by
  classical
  have hact : ∀ g : Fin d → ℤ, Measurable fun x : G => g +ᵥ x := fun g => by
    simp_rw [hτ]; exact (continuous_id.add continuous_const).measurable
  obtain ⟨ρ, hρ, hmin⟩ : ∃ ρ > 0, ∀ g : Fin d → ℤ, Near r g → τ g ≠ 0 → ρ ≤ ‖τ g‖ := by
    have hsub : {g : Fin d → ℤ | Near r g ∧ τ g ≠ 0} ⊆ {g | Near r g} := fun _ hg => hg.1
    have hfin : ((fun g => ‖τ g‖) '' {g | Near r g ∧ τ g ≠ 0}).Finite :=
      ((near_finite r).subset hsub).image _
    rcases Set.eq_empty_or_nonempty ((fun g => ‖τ g‖) '' {g | Near r g ∧ τ g ≠ 0}) with h | h
    · refine ⟨1, one_pos, fun g h1 h2 => ?_⟩
      have : ‖τ g‖ ∈ (fun g => ‖τ g‖) '' {g | Near r g ∧ τ g ≠ 0} := ⟨g, ⟨h1, h2⟩, rfl⟩
      rw [h] at this; exact this.elim
    · obtain ⟨m, ⟨g, hg, rfl⟩, hm⟩ := hfin.exists_minimalFor id _ h
      refine ⟨‖τ g‖, norm_pos_iff.mpr hg.2, fun g' h1 h2 => ?_⟩
      by_contra hlt
      push Not at hlt
      exact absurd (hm (j := ‖τ g'‖) ⟨g', ⟨h1, h2⟩, rfl⟩ hlt.le) (not_le.mpr hlt)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun c : G => Metric.ball c (ρ / 2))
    (fun c => Metric.isOpen_ball) fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨C, h1, h2, h3⟩ := exists_maximal_of_cover hact r
    (t.toList.map fun c : G => Metric.ball c (ρ / 2)) (by
      intro B hB
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hB
      refine ⟨measurableSet_ball, fun x hx g hg hgx => ?_⟩
      by_contra hne
      rw [hτ] at hgx hne
      have h0 : τ g ≠ 0 := fun h => hne (by simp [h])
      have hd := dist_triangle_right (x + τ g) x c
      rw [Metric.mem_ball] at hx hgx
      have : dist (x + τ g) x = ‖τ g‖ := by simp [dist_eq_norm]
      have := hmin g hg h0
      linarith)
  refine ⟨C, h1, h2, fun x => ?_⟩
  obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact h3 _ (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩) x hx

end MarksUnger
