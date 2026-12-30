/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.CellSystem
public import LacunaryHyperbolicCone.Presentation

@[expose] public section

/-!
# Cells in the Cayley graph of a classical C'(1/24) presentation

This file proves the hypotheses of `CellSystem` from Greendlinger's lemma, the vertex potential of
a reduced diagram and the convexity of relators, all taken from the adapted files in
`SmallCancellation`.
-/
noncomputable section
namespace LacunaryHyperbolic

namespace CellGeometry
open Group Relators Finset

section General
variable {S : Type} (P : GraphicalPresentation S)

/-- Generators of H. -/
def gn (x : S) : P.PGroup := P.mkQuot (FreeGroup.of x)

theorem lv_eq (a : S × Bool) : lv (gn P) a = P.mkQuot (evalLetter a) := by
  rcases a with ⟨x, _ | _⟩ <;> simp [lv, evalLetter, gn]

theorem ev_eq (w : List (S × Bool)) : ev (gn P) w = P.evalGroup w := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [ev_cons, ih, lv_eq, show a :: t = [a] ++ t from rfl, P.evalGroup_append]
    simp [GraphicalPresentation.evalGroup_def]

theorem evalWord_mk (w : List (S × Bool)) : evalWord w = FreeGroup.mk w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [show a :: t = [a] ++ t from rfl, evalWord_append, ih, ← FreeGroup.mul_mk,
      evalWord_singleton]
    rcases a with ⟨x, _ | _⟩
    · simp [evalLetter, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    · simp [evalLetter, FreeGroup.of]

theorem geo_eq (w : List (S × Bool)) : Geo (gn P) w ↔ P.IsGeodesicWord w := by
  simp only [Geo, ev_eq]; rfl

theorem edge_mem (s : S → P.PGroup) (x : P.PGroup) (w : List (S × Bool)) (t : ℕ)
    (ht : t < w.length) : edgeOf s (x * ev s (w.take t)) w[t] ∈ edges s x w := by
  induction w generalizing x t with
  | nil => simp at ht
  | cons a w ih =>
    cases t with
    | zero => simp
    | succ t =>
      have := ih (x * lv s a) t (by simpa using ht)
      simp only [List.take_succ_cons, ev_cons, List.getElem_cons_succ, edges_cons, List.mem_cons]
      right; rwa [← mul_assoc]

/-- Cyclic reduction only removes edges. -/
theorem cyc_reduce (s : S → P.PGroup) : ∀ (n : ℕ) (w : List (S × Bool)) (x : P.PGroup),
    w.length ≤ n → FreeGroup.mk w ≠ 1 → ev s w = 1 →
    ∃ y w₀, w₀ ≠ [] ∧ IsCyclicallyReducedWord w₀ ∧ ev s w₀ = 1 ∧
      ∀ e ∈ edges s y w₀, e ∈ edges s x w := by
  intro n
  induction n with
  | zero =>
    intro w x hl hne _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    exact absurd rfl hne
  | succ n ih =>
    intro w x hl hne h1
    by_cases hr : IsReducedWord w
    · by_cases hc : IsCyclicallyReducedWord w
      · exact ⟨x, w, fun h ↦ hne (h ▸ rfl), hc, h1, fun e he ↦ he⟩
      · have hpos : 0 < w.length := by
          by_contra h0
          exact hne (by rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)]; rfl)
        have h0 : w[0] = flipLetter w[w.length - 1] := by
          by_contra hh; exact hc ⟨hr, fun _ ↦ hh⟩
        have h2 : 2 ≤ w.length := by
          by_contra hh
          have h3 : w.length = 1 := by omega
          simp only [h3, Nat.sub_self] at h0
          exact flipLetter_ne _ h0.symm
        obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos hpos
        have ht : t ≠ [] := by rintro rfl; simp at h2
        obtain ⟨m, b, rfl⟩ : ∃ m b, t = m ++ [b] := ⟨_, _, (List.dropLast_append_getLast ht).symm⟩
        have hab : a = flipLetter b := by simpa using h0
        have hba : b = flipLetter a := by rw [hab, flipLetter_flipLetter]
        have hlv : lv s b = (lv s a)⁻¹ := by rw [hba]; exact lv_not s a
        have hm1 : ev s m = 1 := by
          simp only [ev_cons, ev_append, ev_nil, mul_one, hlv] at h1
          have h4 : lv s a * ev s m * (lv s a)⁻¹ = 1 := by rw [mul_assoc]; exact h1
          simpa [mul_inv_eq_one] using h4
        have hmne : FreeGroup.mk m ≠ 1 := by
          intro hm
          apply hne
          rw [show a :: (m ++ [b]) = [a] ++ (m ++ [b]) from rfl, ← FreeGroup.mul_mk,
            ← FreeGroup.mul_mk, hm, one_mul, hba, ← evalWord_mk, ← evalWord_mk,
            evalWord_singleton, evalWord_singleton, evalLetter_flipLetter, mul_inv_cancel]
        obtain ⟨y, w₀, q1, q2, q3, q4⟩ := ih m (x * lv s a) (by simp at hl; omega) hmne hm1
        refine ⟨y, w₀, q1, q2, q3, fun e he ↦ ?_⟩
        rw [edges_cons, edges_append]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (q4 e he))
    · rw [isReducedWord_def] at hr
      push Not at hr
      obtain ⟨i, hi, hflip⟩ := hr
      have hw : w = w.take i ++ (w[i] :: w[i + 1] :: w.drop (i + 2)) := by
        rw [← List.drop_eq_getElem_cons hi, ← List.drop_eq_getElem_cons (by omega : i < w.length),
          List.take_append_drop]
      set u := w.take i
      set v := w.drop (i + 2)
      set a := w[i]
      have hlv : lv s w[i + 1] = (lv s a)⁻¹ := by rw [hflip]; exact lv_not s a
      have hmk : FreeGroup.mk (u ++ v) = FreeGroup.mk w := by
        rw [← evalWord_mk, ← evalWord_mk]
        exact evalWord_take_drop_cancel hi hflip
      obtain ⟨y, w₀, q1, q2, q3, q4⟩ := ih (u ++ v) x (by simp [u, v]; omega) (hmk ▸ hne)
        ((ev_mk s hmk).trans h1)
      refine ⟨y, w₀, q1, q2, q3, fun e he ↦ ?_⟩
      have := q4 e he
      rw [edges_append, List.mem_append] at this
      rw [hw, edges_append, edges_cons, edges_cons, hlv, mul_inv_cancel_right]
      simp only [List.mem_append, List.mem_cons]
      tauto

/-- A walk in the graph, read in H. -/
theorem walk_ev {r : P.Rel} (v₀ : P.V r) {L : ℕ} (p : Fin (L + 1) → P.V r)
    (hp : IsGraphWalk (P.adj r) p) (k : ℕ) (hk : k ≤ L) :
    P.embedVertex r v₀ (p ⟨k, by omega⟩) =
      P.embedVertex r v₀ (p 0) * ev (gn P) ((walkWord (P.lbl r) p).take k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlen : k < (walkWord (P.lbl r) p).length := by simpa using hk
    have hstep := P.embedVertex_step v₀ (hp ⟨k, by omega⟩)
    have hget : (walkWord (P.lbl r) p)[k] = P.lbl r (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) := by
      simp [walkWord]
    rw [← List.take_concat_get' _ _ hlen, ev_append, ← mul_assoc, ← ih (by omega), hget, ev_cons,
      ev_nil, mul_one, lv_eq]
    exact hstep

end General

variable {R : ℕ → Word} (hR : ClassicalData R)

abbrev HH := (Pres R hR).PGroup
abbrev sg : Fin 2 → HH hR := gn (Pres R hR)

def cv (c : HH hR × ℕ) (i : ZMod (rho R c.2)) : HH hR :=
  c.1 * (Pres R hR).embedVertex c.2 (0 : ZMod (rho R c.2)) i

theorem cv_step (c : HH hR × ℕ) (i : ZMod (rho R c.2)) :
    cv hR c (i + 1) = cv hR c i * lv (sg hR) (el R c.2 i) := by
  have h := (Pres R hR).embedVertex_step (r := c.2) (0 : ZMod (rho R c.2)) (u := i) (v := i + 1)
    (Or.inl rfl)
  have hl : (Pres R hR).lbl c.2 i (i + 1) = el R c.2 i := clbl_fwd c.2 i
  rw [cv, h, hl, ← lv_eq, cv, mul_assoc]

theorem hgen (g : HH hR) : ∃ w, ev (sg hR) w = g := by
  obtain ⟨w, hw⟩ := (Pres R hR).exists_word_evalGroup g
  exact ⟨w, by rw [ev_eq, hw]⟩

/-- Lifting of geodesics to the cell. -/
theorem lift_geo (c : HH hR × ℕ) (i j : ZMod (rho R c.2)) (w) (hw : Geo (sg hR) w)
    (h : cv hR c i * ev (sg hR) w = cv hR c j) :
    ∃ q : Fin (w.length + 1) → ZMod (rho R c.2),
      IsGraphWalk (cadj c.2) q ∧ q 0 = i ∧ q (Fin.last _) = j ∧ walkWord (clbl c.2) q = w := by
  refine relator_geodesic_convex (Pres R hR) (by change 12 ≤ 24; norm_num) c.2 0 i j w
    ((geo_eq _ w).mp hw) ?_
  rw [← ev_eq]
  apply mul_left_cancel (a := c.1)
  rw [← mul_assoc]; exact h

theorem cv_conv (c : HH hR × ℕ) (i j : ZMod (rho R c.2)) (w) (hw : Geo (sg hR) w)
    (h : cv hR c i * ev (sg hR) w = cv hR c j) (w₁ w₂) (h12 : w = w₁ ++ w₂) :
    ∃ k, cv hR c k = cv hR c i * ev (sg hR) w₁ := by
  obtain ⟨q, h1, h2, -, h4⟩ := lift_geo hR c i j w hw h
  have hl : w₁.length ≤ w.length := by rw [h12]; simp
  refine ⟨q ⟨w₁.length, by omega⟩, ?_⟩
  have := walk_ev (Pres R hR) (r := c.2) (0 : ZMod (rho R c.2)) q h1 w₁.length hl
  rw [cv, this, h2, show walkWord ((Pres R hR).lbl c.2) q = w from h4, h12, List.take_left,
    ← mul_assoc]; rfl

theorem walk_dist {n L : ℕ} (q : Fin (L + 1) → ZMod (rho R n)) (hq : IsGraphWalk (cadj n) q)
    (k : ℕ) (hk : k ≤ L) : ∃ z : ℤ, z.natAbs ≤ k ∧ (z : ZMod (rho R n)) = q ⟨k, by omega⟩ - q 0 := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨z, h1, h2⟩ := ih (by omega)
    rcases hq ⟨k, by omega⟩ with h | h
    · refine ⟨z + 1, by omega, ?_⟩
      have h' : q ⟨k + 1, by omega⟩ = q ⟨k, by omega⟩ + 1 := h
      rw [h']; push_cast; rw [h2]; ring
    · refine ⟨z - 1, by omega, ?_⟩
      have h' : q ⟨k, by omega⟩ = q ⟨k + 1, by omega⟩ + 1 := h
      push_cast; rw [h2, h']; ring

theorem len_one : len (sg hR) (1 : HH hR) = 0 :=
  Nat.le_zero.mp (by simpa using len_le (sg hR) [])

theorem cv_dist (c : HH hR × ℕ) (i j : ZMod (rho R c.2)) :
    len (sg hR) ((cv hR c i)⁻¹ * cv hR c j) = (j - i).valMinAbs.natAbs := by
  have : NeZero (rho R c.2) := ⟨(pos hR c.2).ne'⟩
  have up : ∀ (i : ZMod (rho R c.2)) (n : ℕ),
      len (sg hR) ((cv hR c i)⁻¹ * cv hR c (i + n)) ≤ n := by
    intro i n
    induction n with
    | zero => simp [len_one]
    | succ n ih =>
      rw [show i + ((n + 1 : ℕ) : ZMod (rho R c.2)) = i + n + 1 by push_cast; ring, cv_step,
        ← mul_assoc]
      refine (len_mul (hgen hR) _ _).trans (Nat.add_le_add ih ?_)
      simpa using len_le (sg hR) [el R c.2 (i + n)]
  apply le_antisymm
  · have hcoe := ZMod.coe_valMinAbs (j - i)
    set m := (j - i).valMinAbs
    rcases le_total 0 m with hm | hm
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm
      have hj : i + (n : ZMod (rho R c.2)) = j := by
        rw [hn] at hcoe; push_cast at hcoe; rw [hcoe]; ring
      have := up i n
      rw [hj] at this; omega
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
      have hj : j + (n : ZMod (rho R c.2)) = i := by
        have : m = -(n : ℤ) := by omega
        rw [this] at hcoe; push_cast at hcoe
        rw [← neg_eq_iff_eq_neg.mpr hcoe.symm]; ring
      have := up j n
      rw [hj, ← len_inv (hgen hR)] at this
      rw [mul_inv_rev, inv_inv] at this; omega
  · obtain ⟨w, hw, hg, hl⟩ := exists_geo (hgen hR) ((cv hR c i)⁻¹ * cv hR c j)
    obtain ⟨q, h1, h2, h3, -⟩ := lift_geo hR c i j w hg (by rw [hw]; group)
    obtain ⟨z, hz, hz'⟩ := walk_dist q h1 w.length le_rfl
    rw [show (⟨w.length, by omega⟩ : Fin (w.length + 1)) = Fin.last _ from rfl, h3, h2] at hz'
    rw [← hl]
    refine le_trans ?_ hz
    exact ZMod.natAbs_min_of_le_div_two _ _ _ (by rw [ZMod.coe_valMinAbs, hz'])
      (ZMod.natAbs_valMinAbs_le _)

/-- Distinct cells share short arcs: the C' condition with trivial symmetries. -/
theorem cv_piece (c c' : HH hR × ℕ) (hne : c ≠ c') (i j : ZMod (rho R c.2))
    (i' j' : ZMod (rho R c'.2)) (hi : cv hR c i = cv hR c' i') (hj : cv hR c j = cv hR c' j') :
    24 * len (sg hR) ((cv hR c i)⁻¹ * cv hR c j) < rho R c.2 := by
  obtain ⟨w, hw, hg, hl⟩ := exists_geo (hgen hR) ((cv hR c i)⁻¹ * cv hR c j)
  obtain ⟨q, h1, h2, -, h4⟩ := lift_geo hR c i j w hg (by rw [hw]; group)
  obtain ⟨q', h1', h2', -, h4'⟩ := lift_geo hR c' i' j' w hg (by rw [hw, ← hi, ← hj]; group)
  have hred := ((geo_eq _ w).mp hg).isReducedWord
  have r1 : IsReducedWalk q := ((Pres R hR).isReducedWalk_iff_isReducedWord (r := c.2) h1).mpr
    (by rw [show walkWord ((Pres R hR).lbl c.2) q = w from h4]; exact hred)
  have r2 : IsReducedWalk q' := ((Pres R hR).isReducedWalk_iff_isReducedWord (r := c'.2) h1').mpr
    (by rw [show walkWord ((Pres R hR).lbl c'.2) q' = w from h4']; exact hred)
  rw [← hl]
  rcases (Pres R hR).smallCanc c.2 c'.2 w.length q q' h1 h1' r1 r2 (h4.trans h4'.symm) with
    ⟨h, τ, hs⟩ | h
  · exfalso
    obtain ⟨g, n⟩ := c
    obtain ⟨g', n'⟩ := c'
    dsimp only at h
    subst h
    have hs : q' 0 = q 0 := hs
    rw [h2, h2'] at hs
    subst hs
    have hi : g * (Pres R hR).embedVertex n (0 : ZMod (rho R n)) (q 0) =
        g' * (Pres R hR).embedVertex n (0 : ZMod (rho R n)) (q 0) := by rw [h2]; exact hi
    exact hne (congrArg (·, n) (mul_right_cancel hi))
  · have h : 24 * w.length < min (rho R c.2) (rho R c'.2) := h
    omega

/-- Greendlinger's lemma placed in the Cayley graph, without signed counting. -/
theorem cv_green (x : HH hR) (w) (h1 : ev (sg hR) w = 1) (hne : FreeGroup.mk w ≠ 1) :
    ∃ c : HH hR × ℕ, 20 * rho R c.2 ≤ 24 * Set.ncard
      {i | edgeOf (sg hR) (cv hR c i) (el R c.2 i) ∈ edges (sg hR) x w} := by
  classical
  obtain ⟨y, w₀, hw0, hcr, hw1, hsub⟩ := cyc_reduce (Pres R hR) (sg hR) w.length w x le_rfl hne h1
  obtain ⟨D, hbd, hred, hns⟩ := exists_reduced_thetaDiagram (Pres R hR) hw0 hcr
    (by rw [← ev_eq]; exact hw1)
  obtain ⟨f, hf, m, arcs, E, hm1, hm5, -, hdisj, -, hE, hE1, hbound, -⟩ :=
    greendlinger_exterior_arcs D hred hns (by change 6 ≤ 24; norm_num)
  obtain ⟨ψ, hψ⟩ := exists_vertex_eval D
  -- potential normalized at the starting point
  let Ψ : D.M.Dart → HH hR := fun d ↦ y * (ψ (vertOf D.M D.dStart))⁻¹ * ψ (vertOf D.M d)
  have hΨα : ∀ d, Ψ (D.M.α d) = Ψ d * lv (sg hR) (D.lbl d) := by
    intro d; simp only [Ψ]; rw [hψ, lv_eq, mul_assoc, mul_assoc, mul_assoc]
  have hΨφ : ∀ d, Ψ (D.M.φ d) = Ψ d * lv (sg hR) (D.lbl d) := by
    intro d
    rw [← hΨα]; simp only [Ψ]
    rw [show vertOf D.M (D.M.φ d) = vertOf D.M (D.M.α d) by
      rw [CombMap.φ_apply]; exact vertOf_σ D.M _]
  -- edges of the boundary
  have hbdy : ∀ d, faceOf D.M d = D.fExt →
      edgeOf (sg hR) (Ψ d) (D.lbl d) ∈ edges (sg hR) x w := by
    intro d hd
    apply hsub
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow D.M.φ D.dStart d).mp
      ((faceOf_eq_iff D.M D.dStart d).mp (D.dStart_mem.trans hd.symm))
    set t := k % cycleLen D.M.φ D.dStart
    have ht : (D.M.φ ^ t) D.dStart = d := by rw [pow_mod_cycleLen, hk]
    have htl : t < D.boundaryWord.length := by
      rw [D.boundaryWord_length]; exact Nat.mod_lt _ (cycleLen_pos _ _)
    have hpot : ∀ n ≤ D.boundaryWord.length,
        Ψ ((D.M.φ ^ n) D.dStart) = y * ev (sg hR) (D.boundaryWord.take n) := by
      intro n
      induction n with
      | zero => intro _; simp [Ψ]
      | succ n ih =>
        intro hn
        rw [pow_succ', Equiv.Perm.mul_apply, hΨφ, ih (by omega),
          ← List.take_concat_get' _ _ (by omega : n < D.boundaryWord.length), ev_append,
          D.boundaryWord_getElem]
        simp [mul_assoc]
    have := edge_mem (Pres R hR) (sg hR) y D.boundaryWord t htl
    rw [← hpot t htl.le, D.boundaryWord_getElem, ht] at this
    rwa [hbd] at this
  have hopp : ∀ d, faceOf D.M (D.M.α d) = D.fExt →
      edgeOf (sg hR) (Ψ d) (D.lbl d) ∈ edges (sg hR) x w := by
    intro d hd
    have := hbdy _ hd
    rw [hΨα, D.lbl_α] at this
    rwa [show flipLetter (D.lbl d) = ((D.lbl d).1, !(D.lbl d).2) from rfl, edgeOf_inv] at this
  -- cell associated with the face
  obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f
  change faceOf D.M d₀ = f at hd₀
  set N := cycleLen D.M.φ d₀ with hN
  have hfl : D.faceLen f = N := by rw [← hd₀, D.faceLen_eq_cycleLen]
  let n : ℕ := D.rel f hf
  have : NeZero (rho R n) := ⟨(pos hR n).ne'⟩
  let fw : Fin (N + 1) → ZMod (rho R n) := D.faceWalk f hf d₀ hd₀ N
  have hfw : IsGraphWalk (cadj n) fw := D.isGraphWalk_faceWalk f hf d₀ hd₀ N
  obtain ⟨b, hb⟩ := monotone_walk n fw hfw (D.isReducedWalk_faceWalk hred.1 f hf d₀ hd₀ N)
  let c : HH hR × ℕ :=
    (Ψ d₀ * ((Pres R hR).embedVertex n (0 : ZMod (rho R n)) (fw 0))⁻¹, n)
  have hlet : ∀ k (hk : k < N), D.lbl ((D.M.φ ^ k) d₀) = lw R n b (fw 0) k := by
    intro k hk
    rw [← walk_letter hR n fw b hb k hk]
    have hw := D.walkWord_faceWalk f hf d₀ hd₀ N
    have h1 : k < (walkWord (clbl n) fw).length := by simpa using hk
    have h2 : (walkWord (clbl n) fw)[k] =
        ((List.finRange N).map fun i ↦ D.lbl ((D.M.φ ^ i.val) d₀))[k]'(by simpa using hk) := by
      congr 1
    simpa [walkWord] using h2.symm
  have hver : ∀ k (hk : k ≤ N), Ψ ((D.M.φ ^ k) d₀) = cv hR c (fw ⟨k, by omega⟩) := by
    intro k hk
    induction k with
    | zero => simp [cv, c]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hΨφ, ih (by omega), hlet k (by omega),
        ← walk_letter hR n fw b hb k (by omega)]
      have h := (Pres R hR).embedVertex_step (r := n) (0 : ZMod (rho R n))
        (hfw ⟨k, by omega⟩)
      have h' : (Pres R hR).embedVertex n (0 : ZMod (rho R n)) (fw ⟨k + 1, by omega⟩) =
          (Pres R hR).embedVertex n (0 : ZMod (rho R n)) (fw ⟨k, by omega⟩) *
            lv (sg hR) (clbl n (fw ⟨k, by omega⟩) (fw ⟨k + 1, by omega⟩)) := by
        rw [lv_eq]; exact h
      simp only [cv, c]
      rw [h', mul_assoc]
  -- position in the cycle of each edge of the face
  let ps : ℕ → ZMod (rho R n) := fun k ↦ if b then fw 0 + k else fw 0 - 1 - k
  have hedge : ∀ k (hk : k < N), edgeOf (sg hR) (Ψ ((D.M.φ ^ k) d₀)) (D.lbl ((D.M.φ ^ k) d₀)) =
      edgeOf (sg hR) (cv hR c (ps k)) (el R n (ps k)) := by
    intro k hk
    rw [hver k hk.le, hlet k hk, hb k hk.le]
    cases b
    · simp only [Bool.false_eq_true, ite_false, lw, ps]
      have hs : fw 0 - (k : ZMod (rho R n)) = (fw 0 - 1 - k) + 1 := by ring
      rw [hs, cv_step hR c]
      exact edgeOf_inv (sg hR) _ _
    · simp only [ite_true, lw, ps]
  -- the face goes q times around the cycle
  have hclosed : fw 0 = fw (Fin.last N) := by
    simp only [fw, ThetaDiagram.faceWalk, Fin.val_zero, Fin.val_last]
    congr 1
    exact (pow_cycleLen D.M.φ d₀).symm
  have hdvd : rho R n ∣ N := by
    have h := hb N le_rfl
    rw [show (⟨N, by omega⟩ : Fin (N + 1)) = Fin.last N from rfl, ← hclosed] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    cases b
    · simpa using h.symm
    · simpa using h
  obtain ⟨q, hq⟩ := hdvd
  have hNpos : 0 < N := cycleLen_pos _ _
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  set I : Set (ZMod (rho R n)) :=
    {i | edgeOf (sg hR) (cv hR c i) (el R n i) ∈ edges (sg hR) x w} with hI
  let X : Finset D.M.Dart := univ.filter fun d ↦ faceOf D.M d = f ∧ faceOf D.M (D.M.α d) = D.fExt
  let Kk : Finset ℕ := (range N).filter fun k ↦ faceOf D.M (D.M.α ((D.M.φ ^ k) d₀)) = D.fExt
  have hX1 : ∑ r ∈ E, (arcs r).len ≤ X.card := by
    have : (E.sigma fun r ↦ range (arcs r).len).card = ∑ r ∈ E, (arcs r).len := by
      simp [Finset.card_sigma]
    rw [← this]
    refine Finset.card_le_card_of_injOn (fun p ↦ (D.M.φ ^ p.2) (arcs p.1).start) ?_ ?_
    · rintro ⟨r, j⟩ hp
      have hp := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
      have hr := hp.1
      have hj := Finset.mem_range.mp hp.2
      simp only [X, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨(faceOf_pow_φ D.M j _).trans (arcs r).start_mem,
        ((arcs r).opp_face j hj).trans ((hE r).mp hr)⟩
    · rintro ⟨r, j⟩ hp ⟨r', j'⟩ hp' h
      have hj := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
      have hj' := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp')).2
      obtain ⟨rfl, rfl⟩ := hdisj r r' j j' hj hj' h
      rfl
  have hX2 : X.card ≤ Kk.card := by
    refine (Finset.card_le_card ?_).trans
      (Finset.card_image_le (f := fun k ↦ (D.M.φ ^ k) d₀) (s := Kk))
    intro d hd
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow D.M.φ d₀ d).mp
      ((faceOf_eq_iff D.M d₀ d).mp (hd₀.trans hd.1.symm))
    have ht : (D.M.φ ^ (k % N)) d₀ = d := by rw [hN, pow_mod_cycleLen, hk]
    refine Finset.mem_image.mpr ⟨k % N, ?_, ht⟩
    simp only [Kk, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hNpos, by rw [ht]; exact hd.2⟩
  have hX3 : Kk.card ≤ q * I.toFinset.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := ps) ?_ q ?_
    · intro k hk
      simp only [Kk, Finset.mem_filter, Finset.mem_range] at hk
      rw [Set.mem_toFinset, hI, Set.mem_ofPred_eq, ← hedge k hk.1]
      exact hopp _ hk.2
    · intro i _
      rw [← Finset.card_range q]
      refine Finset.card_le_card_of_injOn (fun k ↦ k / rho R n) ?_ ?_
      · intro k hk
        simp only [Kk, Finset.coe_filter, Finset.mem_filter, Finset.mem_range,
          Set.mem_ofPred_eq] at hk
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by rw [← hq]; exact hk.1.1)
      · intro k hk k' hk' h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hk hk'
        have hps : ps k = ps k' := hk.2.trans hk'.2.symm
        have hcast : (k : ZMod (rho R n)) = k' := by
          simp only [ps] at hps
          cases b
          · simpa using hps
          · simpa using hps
        have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
        have h : k / rho R n = k' / rho R n := h
        rw [← Nat.div_add_mod k (rho R n), ← Nat.div_add_mod k' (rho R n), h, hmod]
  refine ⟨c, ?_⟩
  change 20 * rho R n ≤ 24 * I.ncard
  rw [Set.ncard_eq_toFinset_card']
  have hb20 : 20 * N ≤ 24 * ∑ r ∈ E, (arcs r).len := by
    have h : (24 - (m - E.card)) * D.faceLen f ≤ 24 * ∑ r ∈ E, (arcs r).len := hbound
    rw [hfl] at h
    exact (Nat.mul_le_mul_right N (by omega)).trans h
  have hfin : q * (20 * rho R n) ≤ q * (24 * I.toFinset.card) := by
    calc q * (20 * rho R n) = 20 * N := by rw [hq]; ring
      _ ≤ 24 * (q * I.toFinset.card) :=
        hb20.trans (Nat.mul_le_mul_left _ (hX1.trans (hX2.trans hX3)))
      _ = q * (24 * I.toFinset.card) := by ring
  exact Nat.le_of_mul_le_mul_left hfin hqpos

/-- The cells of the presentation form a `CellSystem`. -/
def cells : CellSystem (sg hR) where
  I := HH hR × ℕ
  ρ c := rho R c.2
  hρ c := long hR c.2
  v c := cv hR c
  l c := el R c.2
  step c i := cv_step hR c i
  gen := hgen hR
  dist c i j := cv_dist hR c i j
  conv c i j w hw h w₁ w₂ h12 := cv_conv hR c i j w hw h w₁ w₂ h12
  piece c c' hne i j i' j' hi hj := cv_piece hR c c' hne i j i' j' hi hj
  green x w h1 hne := cv_green hR x w h1 hne

/-- The word of the cell is the relator. -/
theorem fw_rel (c : HH hR × ℕ) :
    (cells hR).fw c (0 : ZMod (rho R c.2)) (rho R c.2) = R c.2 := by
  refine List.ext_getElem ((cells hR).fw_length c _ _) fun k h1 h2 ↦
    ((cells hR).fw_get c _ _ k h1).trans ?_
  change el R c.2 (0 + (k : ZMod (rho R c.2))) = _
  rw [zero_add, el, ZMod.val_cast_of_lt h2, List.getD_eq_getElem _ _ h2]

end CellGeometry

end LacunaryHyperbolic
