/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.Basic

/-!
# Tools for the induction

Degrees, changes of one coordinate, permutations, scalars and the class `𝒜` of Kuroda, §6.
-/

@[expose] public noncomputable section

open MvPolynomial Nagata
namespace NagataWild
namespace Induct
variable {k : Type*} [Field k]

/-! ### Degrees -/

/-- In rank 3, two polynomials of the same positive degree cancel after scaling. -/
lemma gr_cancel {f g : P k} (hpos : 0 < gr f) (h : gr g = gr f) :
    ∃ c : k, c ≠ 0 ∧ gr (f + C c * g) < gr f := by
  obtain ⟨c, hc, h'⟩ := exists_cancel (ne_zero_of_gr_pos hpos) (ne_zero_of_gr_pos (h ▸ hpos)) h.symm
  refine ⟨-c, neg_ne_zero.mpr hc, ?_⟩
  rw [show f + C (-c) * g = f - C c * g by rw [map_neg]; ring]
  rcases h' with h' | h'
  · exact h'
  · rw [sub_eq_zero.mpr h', gr_zero]; exact hpos

/-! ### The Jacobian matrix -/

lemma euler_C_mul (i : Fin 3) (c : k) (f : P k) : euler i (C c * f) = C c * euler i f := by
  rw [euler_mul, euler_C]; ring

def jac (F : Fin 3 → P k) : Matrix (Fin 3) (Fin 3) (P k) := Matrix.of fun j i => euler i (F j)

lemma indep3_iff (F : Fin 3 → P k) : Indep3 F ↔ (jac F).det ≠ 0 := by
  have : triple (F 0) (F 1) (F 2) = (jac F).det := by
    rw [Matrix.det_fin_three]; simp only [triple, bracket, jac, Matrix.of_apply]; ring
  rw [Indep3, this]

lemma indep3_perm (σ : Equiv.Perm (Fin 3)) (F : Fin 3 → P k) : Indep3 (F ∘ σ) ↔ Indep3 F := by
  rw [indep3_iff, indep3_iff, show jac (F ∘ σ) = (jac F).submatrix σ id from rfl,
    Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Multiply each coordinate by a scalar. -/
def scale (c : Fin 3 → k) (F : Fin 3 → P k) : Fin 3 → P k := fun i => C (c i) * F i

lemma indep3_scale {c : Fin 3 → k} (hc : ∀ i, c i ≠ 0) (F : Fin 3 → P k) :
    Indep3 (scale c F) ↔ Indep3 F := by
  have : triple (scale c F 0) (scale c F 1) (scale c F 2) =
      C (c 0 * c 1 * c 2) * triple (F 0) (F 1) (F 2) := by
    simp only [triple, bracket, scale, euler_C_mul, map_mul]; ring
  rw [Indep3, Indep3, this]
  simp [hc 0, hc 1, hc 2]

/-- The elementary change of the coordinate `i`. -/
def move (F : Fin 3 → P k) (i : Fin 3) (q : P k) : Fin 3 → P k := Function.update F i (F i + q)

@[simp] lemma move_same (F : Fin 3 → P k) (i : Fin 3) (q : P k) : move F i q i = F i + q :=
    by simp [move]
lemma move_ne (F : Fin 3 → P k) {i j : Fin 3} (h : j ≠ i) (q : P k) : move F i q j = F j := by
  simp [move, h]

@[simp] lemma move_move (F : Fin 3 → P k) (i : Fin 3) (p q : P k) :
    move (move F i p) i q = move F i (p + q) := by
  simp [move, add_assoc]
lemma move_zero (F : Fin 3 → P k) (i : Fin 3) : move F i 0 = F := by simp [move]
lemma move_comm (F : Fin 3 → P k) {i j : Fin 3} (h : i ≠ j) (p q : P k) :
    move (move F i p) j q = move (move F j q) i p := by
  unfold move
  rw [Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]

lemma others_move (F : Fin 3 → P k) (i : Fin 3) (q : P k) : others (move F i q) i = others F i := by
  unfold others; congr 1
  apply Set.image_congr
  intro j hj; exact move_ne F hj q

lemma mem_others {F : Fin 3 → P k} {i j : Fin 3} (h : j ≠ i) : F j ∈ others F i :=
  Algebra.subset_adjoin ⟨j, h, rfl⟩

lemma others_perm (σ : Equiv.Perm (Fin 3)) (F : Fin 3 → P k) (i : Fin 3) :
    others (F ∘ σ) i = others F (σ i) := by
  unfold others; congr 1; ext q
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨σ j, fun h => hj (σ.injective h), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨σ.symm j, fun h => hj (by simp [← h]), by simp⟩

lemma move_perm (σ : Equiv.Perm (Fin 3)) (F : Fin 3 → P k) (i : Fin 3) (q : P k) :
    move (F ∘ σ) i q = move F (σ i) q ∘ σ := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [move_ne _ h, Function.comp, Function.comp, move_ne _ (fun h' => h (σ.injective h'))]

lemma adjoin_scale (c : Fin 3 → k) (hc : ∀ i, c i ≠ 0) (F : Fin 3 → P k) (s : Set (Fin 3)) :
    Algebra.adjoin k (scale c F '' s) = Algebra.adjoin k (F '' s) := by
  apply le_antisymm <;> rw [Algebra.adjoin_le_iff] <;> rintro _ ⟨j, hj, rfl⟩
  · exact mul_mem (Subalgebra.algebraMap_mem _ (c j)) (Algebra.subset_adjoin ⟨j, hj, rfl⟩)
  · have h : F j = C (c j)⁻¹ * scale c F j := by
      rw [scale, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc j), map_one, one_mul]
    change F j ∈ _
    rw [h]
    exact mul_mem (Subalgebra.algebraMap_mem _ (c j)⁻¹) (Algebra.subset_adjoin ⟨j, hj, rfl⟩)

lemma others_scale (c : Fin 3 → k) (hc : ∀ i, c i ≠ 0) (F : Fin 3 → P k) (i : Fin 3) :
    others (scale c F) i = others F i := adjoin_scale c hc F _

/-- The differential of an element of `others F i` is a combination of those of the other
coordinates. -/
lemma euler_others {F : Fin 3 → P k} {i : Fin 3} {q : P k} (hq : q ∈ others F i) :
    ∃ a : Fin 3 → P k, a i = 0 ∧ ∀ l, euler l q = ∑ j, a j * euler l (F j) := by
  unfold others at hq
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨Pi.single j 1, Pi.single_eq_of_ne (Ne.symm hj) _, fun l => by
      simp [Pi.single_apply]⟩
  | algebraMap r => exact ⟨0, rfl, fun l => by simp [MvPolynomial.algebraMap_eq]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, h⟩ := hx; obtain ⟨b, hb, h'⟩ := hy
    refine ⟨a + b, by simp [ha, hb], fun l => ?_⟩
    rw [euler_add, h, h', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, h⟩ := hx; obtain ⟨b, hb, h'⟩ := hy
    refine ⟨fun j => a j * y + x * b j, by simp [ha, hb], fun l => ?_⟩
    rw [euler_mul, h, h', Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

lemma indep3_move {F : Fin 3 → P k} (hF : Indep3 F) {i : Fin 3} {q : P k} (hq : q ∈ others F i) :
    Indep3 (move F i q) := by
  obtain ⟨a, ha, h⟩ := euler_others hq
  have : triple (move F i q 0) (move F i q 1) (move F i q 2) = triple (F 0) (F 1) (F 2) := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha h ⊢ <;>
      simp only [move_same, move_ne _ (show (1 : Fin 3) ≠ 0 by decide),
        move_ne _ (show (2 : Fin 3) ≠ 0 by decide), move_ne _ (show (0 : Fin 3) ≠ 1 by decide),
        move_ne _ (show (2 : Fin 3) ≠ 1 by decide), move_ne _ (show (0 : Fin 3) ≠ 2 by decide),
        move_ne _ (show (1 : Fin 3) ≠ 2 by decide), triple, bracket, euler_add, h,
        Fin.sum_univ_three, ha] <;> ring
  rw [Indep3, this]; exact hF

/-! ### The total degree -/

lemma grT_eq (F : Fin 3 → P k) : grT F = ∑ i, gr (F i) := by rw [Fin.sum_univ_three]; rfl

lemma grT_perm (σ : Equiv.Perm (Fin 3)) (F : Fin 3 → P k) : grT (F ∘ σ) = grT F := by
  rw [grT_eq, grT_eq]; exact Equiv.sum_comp σ (fun i => gr (F i))

lemma grT_scale {c : Fin 3 → k} (hc : ∀ i, c i ≠ 0) (F : Fin 3 → P k) : grT (scale c F) = grT F :=
    by
  simp only [grT, scale, gr_C_mul (hc _)]

lemma grT_move (F : Fin 3 → P k) (i : Fin 3) (q : P k) :
    grT (move F i q) = grT F - gr (F i) + gr (F i + q) := by
  fin_cases i <;> simp [grT, move] <;> ring

/-- The exponent whose weight is the total degree. -/
def exT (F : Fin 3 → P k) : Fin 3 →₀ ℕ := ex (F 0) + ex (F 1) + ex (F 2)
lemma weight_exT (F : Fin 3 → P k) : weight (exT F) = grT F := by
  simp only [exT, weight_add, grT, gr]

/-! ### Scalars in quasi Shestakov–Umirbaev reductions -/

lemma gr2_scale {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (f g : P k) :
    gr2 (C a * f) (C b * g) = gr2 f g := by
  unfold gr2; congr 1; funext ij
  have : bracket (C a * f) (C b * g) ij.1 ij.2 = C (a * b) * bracket f g ij.1 ij.2 := by
    simp only [bracket, euler_C_mul, map_mul]; ring
  rw [this, gr_C_mul (mul_ne_zero ha hb)]

lemma quasiSU_scale {F G : Fin 3 → P k} (h : QuasiSU F G) {c : Fin 3 → k} (hc : ∀ i, c i ≠ 0) :
    QuasiSU (scale c F) (scale c G) := by
  have hg : ∀ (H : Fin 3 → P k) i, gr (scale c H i) = gr (H i) := fun H i => gr_C_mul (hc i) _
  have hd : ∀ i, scale c G i - scale c F i = C (c i) * (G i - F i) := fun i => by
    simp only [scale]; ring
  have hm : ∀ {S : Subalgebra k (P k)} (i) {x : P k}, x ∈ S → C (c i) * x ∈ S :=
    fun i _ hx => mul_mem (Subalgebra.algebraMap_mem _ (c i)) hx
  have h1 : Algebra.adjoin k {scale c F 2} = Algebra.adjoin k {F 2} := by
    simpa using adjoin_scale c hc F {2}
  refine ⟨(indep3_scale hc F).mpr h.indF, (indep3_scale hc G).mpr h.indG, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hd, ← others_0, others_scale c hc, others_0]; exact hm 0 h.su1a
  · rw [hd, h1]; exact hm 1 h.su1b
  · rw [hd, ← others_2, others_scale c hc, others_2]; exact hm 2 h.su1c
  · simpa only [hg] using h.su2a
  · simpa only [hg] using h.su2b
  · simpa only [hg] using h.su3a
  · simpa only [hg] using h.su3b
  · simpa only [hg] using h.su4a
  · simpa only [hg] using h.su4b
  · simpa only [hg] using h.su5
  · have := h.su6
    simp only [hg]
    rwa [show gr2 (scale c G 0) (scale c G 1) = gr2 (G 0) (G 1) from gr2_scale (hc 0) (hc 1) _ _]

/-! ### The class `𝒜` -/

/-- Triples that can be reduced step by step to the minimal degree. -/
inductive ClassA : (Fin 3 → P k) → Prop
  | base {F} (h : Indep3 F) (hd : grT F ≤ weightSum) : ClassA F
  | elem {F} (h : Indep3 F) (i : Fin 3) (q : P k) (hq : q ∈ others F i)
      (hlt : gr (F i + q) < gr (F i)) (hA : ClassA (move F i q)) : ClassA F
  | su {F} (σ : Equiv.Perm (Fin 3)) (G : Fin 3 → P k) (h : QuasiSU (F ∘ σ) G) (hA : ClassA G) :
      ClassA F

lemma ClassA.indep3 {F : Fin 3 → P k} (h : ClassA F) : Indep3 F := by
  cases h with
  | base h _ => exact h
  | elem h _ _ _ _ _ => exact h
  | su σ G h _ => exact (indep3_perm σ F).mp h.indF

lemma ClassA.perm {F : Fin 3 → P k} (h : ClassA F) (τ : Equiv.Perm (Fin 3)) : ClassA (F ∘ τ) := by
  induction h with
  | base h hd => exact .base ((indep3_perm τ _).mpr h) (by rwa [grT_perm])
  | @elem F h i q hq hlt _ ih =>
    refine .elem ((indep3_perm τ _).mpr h) (τ.symm i) q ?_ ?_ ?_
    · rwa [others_perm, τ.apply_symm_apply]
    · simpa using hlt
    · rw [move_perm, τ.apply_symm_apply]; exact ih
  | @su F σ G h hA _ =>
    refine .su (τ⁻¹ * σ) G ?_ hA
    convert h using 1
    funext i; simp

lemma ClassA.scale {F : Fin 3 → P k} (h : ClassA F) {c : Fin 3 → k} (hc : ∀ i, c i ≠ 0) :
    ClassA (scale c F) := by
  induction h generalizing c with
  | base h hd => exact .base ((indep3_scale hc _).mpr h) (by rwa [grT_scale hc])
  | @elem F h i q hq hlt _ ih =>
    have he : Induct.scale c F i + C (c i) * q = C (c i) * (F i + q) :=
        by simp only [Induct.scale]; ring
    refine .elem ((indep3_scale hc _).mpr h) i (C (c i) * q) ?_ ?_ ?_
    · rw [others_scale c hc]; exact mul_mem (Subalgebra.algebraMap_mem _ (c i)) hq
    · rw [he, gr_C_mul (hc i)]; simpa only [Induct.scale, gr_C_mul (hc i)] using hlt
    · convert ih hc using 1
      funext j
      by_cases hj : j = i
      · subst hj; rw [move_same, he]; simp [Induct.scale]
      · rw [move_ne _ hj]; simp only [Induct.scale, move_ne _ hj]
  | @su F σ G h hA ih =>
    refine .su σ (Induct.scale (c ∘ σ) G) ?_ (ih fun i => hc (σ i))
    exact quasiSU_scale h (c := c ∘ σ) fun i => hc (σ i)

lemma ClassA.perm_iff {F : Fin 3 → P k} (τ : Equiv.Perm (Fin 3)) : ClassA (F ∘ τ) ↔ ClassA F := by
  refine ⟨fun h => ?_, fun h => h.perm τ⟩
  have := h.perm τ⁻¹
  convert this using 1
  funext i; simp

/-- `i ∈ I_F`: there is an elementary reduction at `i` that stays in `𝒜`. -/
def InI (F : Fin 3 → P k) (i : Fin 3) : Prop :=
  ∃ q ∈ others F i, gr (F i + q) < gr (F i) ∧ ClassA (move F i q)

lemma inI_perm (σ : Equiv.Perm (Fin 3)) (F : Fin 3 → P k) (i : Fin 3) :
    InI (F ∘ σ) i ↔ InI F (σ i) := by
  unfold InI
  simp only [others_perm, move_perm, ClassA.perm_iff, Function.comp]

lemma ClassA.inv {F : Fin 3 → P k} (h : ClassA F) (hd : weightSum < grT F) :
    (∃ i, InI F i) ∨ ∃ (σ : Equiv.Perm (Fin 3)) (G : Fin 3 → P k), QuasiSU (F ∘ σ) G ∧ ClassA G :=
        by
  cases h with
  | base _ h' => exact absurd hd (not_lt.mpr h')
  | elem _ i q hq hlt hA => exact .inl ⟨i, q, hq, hlt, hA⟩
  | su σ G h hA => exact .inr ⟨σ, G, h, hA⟩

/-- Every elementary change of the triple stays in `𝒜` (6.2 with its remark). -/
def Stable (F : Fin 3 → P k) : Prop := ∀ i, ∀ q ∈ others F i, ClassA (move F i q)

lemma stable_of_le {F : Fin 3 → P k} (h : ClassA F)
    (hc : ∀ i, ∀ q ∈ others F i, gr (F i + q) ≤ gr (F i) → ClassA (move F i q)) : Stable F := by
  intro i q hq
  rcases le_or_gt (gr (F i + q)) (gr (F i)) with hle | hgt
  · exact hc i q hq hle
  · refine .elem (indep3_move h.indep3 hq) i (-q) ?_ ?_ ?_
    · rw [others_move]; exact neg_mem hq
    · rw [move_same]; simpa using hgt
    · rw [move_move]; simpa [move_zero] using h

end Induct
end NagataWild
