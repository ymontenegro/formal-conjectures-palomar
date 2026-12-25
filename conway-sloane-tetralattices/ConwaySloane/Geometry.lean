/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import ConwaySloane.Coordinates

/-!
# The lattices `L₊` and `L₋` in `ℝ⁴`, and their duals
-/

@[expose] public section

open Matrix

namespace ConwaySloane

/-- Euclidean space `ℝ⁴`. -/
abbrev E := EuclideanSpace ℝ (Fin 4)

/-- The vector of `ℝ⁴` with coordinates `√aᵢ · vᵢ / √12`. -/
noncomputable def emb (a : Fin 4 → ℝ) (v : Fin 4 → ℤ) : E :=
  WithLp.toLp 2 fun i => √(a i) * v i / √12

lemma L_def (s : ℤ) (a : Fin 4 → ℝ) :
    L s a = Submodule.span ℤ (Set.range fun j => emb a fun i => T s i j) := rfl

@[simp] lemma emb_apply (a : Fin 4 → ℝ) (v : Fin 4 → ℤ) (i : Fin 4) :
    emb a v i = √(a i) * v i / √12 := rfl

lemma sum_emb (s : ℤ) (a : Fin 4 → ℝ) (c : Fin 4 → ℤ) :
    ∑ j, c j • emb a (fun i => T s i j) = emb a (T s *ᵥ c) := by
  ext i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, emb_apply,
    mulVec, dotProduct, Int.cast_sum, Int.cast_mul, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
    Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma mem_L {s : ℤ} (hs : s = 1 ∨ s = -1) (a : Fin 4 → ℝ) (x : E) :
    x ∈ L s a ↔ ∃ v, Mem s v ∧ emb a v = x := by
  rw [L_def, Submodule.mem_span_range_iff_exists_fun]
  simp only [sum_emb]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, (mem_iff hs _).2 ⟨c, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := (mem_iff hs v).1 hv
    exact ⟨c, rfl⟩

lemma sqrt12 : √(12 : ℝ) * √12 = 12 := Real.mul_self_sqrt (by norm_num)

lemma sqrt12_ne : √(12 : ℝ) ≠ 0 := by positivity

lemma inner_emb {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (v w : Fin 4 → ℤ) :
    inner ℝ (emb a v) (emb a w) = B a v w / 12 := by
  simp only [PiLp.inner_apply, emb_apply, B, Finset.sum_div, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Real.mul_self_sqrt (ha i).le
  rw [div_mul_div_comm, sqrt12]
  congr 1
  linear_combination (v i * w i : ℝ) * h

lemma emb_injective {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) : Function.Injective (emb a) := by
  intro v w h
  ext i
  have h1 := congrArg (fun x : E => x i) h
  simp only [emb_apply] at h1
  have h2 := (Real.sqrt_pos.2 (ha i)).ne'
  have h3 := mul_left_cancel₀ h2 ((div_left_inj₀ sqrt12_ne).1 h1)
  exact_mod_cast h3

lemma linearIndependent_col {s : ℤ} (hs : s = 1 ∨ s = -1) {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) :
    LinearIndependent ℝ fun j => emb a fun i => T s i j := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ i, ∑ j, g j * (T s i j : ℝ) = 0 := by
    intro i
    have h1 := congrArg (fun x : E => x i) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, emb_apply,
      smul_eq_mul, PiLp.zero_apply] at h1
    have h2 : √(a i) / √12 ≠ 0 := div_ne_zero (Real.sqrt_pos.2 (ha i)).ne' sqrt12_ne
    refine (mul_eq_zero.1 (?_ : √(a i) / √12 * _ = 0)).resolve_left h2
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  simp [T, Fin.sum_univ_four] at k0 k1 k2 k3
  rcases hs with rfl | rfl <;> intro i <;> fin_cases i <;> simp at k0 k1 k2 k3 ⊢ <;> linarith

/-- The generators form a basis of `ℝ⁴`. -/
noncomputable def basis {s : ℤ} (hs : s = 1 ∨ s = -1) {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) :
    Module.Basis (Fin 4) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_col hs ha) (by simp)

lemma L_eq_span {s : ℤ} (hs : s = 1 ∨ s = -1) {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) :
    L s a = Submodule.span ℤ (Set.range (basis hs ha)) := by
  rw [basis, coe_basisOfLinearIndependentOfCardEqFinrank, L_def]

theorem discrete_L {s : ℤ} (hs : s = 1 ∨ s = -1) {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) :
    DiscreteTopology (L s a) := by
  rw [L_eq_span hs ha]; infer_instance

theorem isZLattice_L {s : ℤ} (hs : s = 1 ∨ s = -1) {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i)
    [DiscreteTopology (L s a)] : IsZLattice ℝ (L s a) where
  span_top := by rw [L_eq_span hs ha]; exact ZSpan.span_top _

/-- The dual lattice: vectors with integral inner product with every vector of `Λ`. -/
def dual (Λ : Submodule ℤ E) : Submodule ℤ E where
  carrier := {x | ∀ y ∈ Λ, ∃ n : ℤ, inner ℝ x y = n}
  zero_mem' := fun y _ => ⟨0, by simp⟩
  add_mem' := by
    intro x x' hx hx' y hy
    obtain ⟨n, hn⟩ := hx y hy
    obtain ⟨m, hm⟩ := hx' y hy
    exact ⟨n + m, by rw [inner_add_left, hn, hm]; push_cast; rfl⟩
  smul_mem' := by
    intro c x hx y hy
    obtain ⟨n, hn⟩ := hx y hy
    refine ⟨c * n, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ c x, real_inner_smul_left, hn]; push_cast; rfl

lemma mem_dual {Λ : Submodule ℤ E} {x : E} :
    x ∈ dual Λ ↔ ∀ y ∈ Λ, ∃ n : ℤ, inner ℝ x y = n := Iff.rfl

/-- The dual of `L s a` is `L s a⁻¹`, with the same sign `s`. -/
theorem dual_L {s : ℤ} (hs : s = 1 ∨ s = -1) {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) :
    dual (L s a) = L s a⁻¹ := by
  have hsq : ∀ i, √(a i) ≠ 0 := fun i => (Real.sqrt_pos.2 (ha i)).ne'
  ext x
  rw [mem_dual]
  constructor
  · intro h
    have hc : ∀ j, ∃ n : ℤ, inner ℝ x (emb a fun i => T s i j) = n := fun j =>
      h _ (Submodule.subset_span ⟨j, rfl⟩)
    choose n hn using hc
    rw [mem_L hs]
    refine ⟨T s *ᵥ n, (mem_iff hs _).2 ⟨n, rfl⟩, ?_⟩
    simp only [PiLp.inner_apply, emb_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_four] at hn
    have n0 := hn 0
    have n1 := hn 1
    have n2 := hn 2
    have n3 := hn 3
    simp [T] at n0 n1 n2 n3
    ext i
    have hx : ∀ r : ℝ, r = √(a i) * x i * √12 → (√(a i))⁻¹ * r / √12 = x i := by
      rintro r rfl
      field_simp [hsq i, sqrt12_ne]
    simp only [emb_apply, Pi.inv_apply, Real.sqrt_inv]
    apply hx
    have e : √(12 : ℝ) = 12 / √12 := by rw [eq_div_iff sqrt12_ne, sqrt12]
    rw [T_mulVec]
    rcases hs with rfl | rfl <;> fin_cases i <;> simp at n0 n1 n2 n3 ⊢ <;> first
      | linear_combination (-3) * n0 + (-1) * n1 + (-1) * n2 + (-1) * n3 - (√(a 0) * x 0) * e
      | linear_combination (1) * n0 + (-3) * n1 + (1) * n2 + (-1) * n3 - (√(a 1) * x 1) * e
      | linear_combination (1) * n0 + (-1) * n1 + (-3) * n2 + (1) * n3 - (√(a 2) * x 2) * e
      | linear_combination (1) * n0 + (1) * n1 + (-1) * n2 + (-3) * n3 - (√(a 3) * x 3) * e
      | linear_combination (3) * n0 + (-1) * n1 + (-1) * n2 + (-1) * n3 - (√(a 0) * x 0) * e
      | linear_combination (1) * n0 + (3) * n1 + (1) * n2 + (-1) * n3 - (√(a 1) * x 1) * e
      | linear_combination (1) * n0 + (-1) * n1 + (3) * n2 + (1) * n3 - (√(a 2) * x 2) * e
      | linear_combination (1) * n0 + (1) * n1 + (-1) * n2 + (3) * n3 - (√(a 3) * x 3) * e
  · intro hx y hy
    obtain ⟨v, hv, rfl⟩ := (mem_L hs _ _).1 hx
    obtain ⟨w, hw, rfl⟩ := (mem_L hs _ _).1 hy
    obtain ⟨p, rfl⟩ := (mem_iff hs v).1 hv
    obtain ⟨q, rfl⟩ := (mem_iff hs w).1 hw
    refine ⟨p ⬝ᵥ q, ?_⟩
    have e1 : inner ℝ (emb a⁻¹ (T s *ᵥ p)) (emb a (T s *ᵥ q)) =
        (((T s *ᵥ p) ⬝ᵥ (T s *ᵥ q) : ℤ) : ℝ) / 12 := by
      simp only [PiLp.inner_apply, emb_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        Int.cast_sum, Finset.sum_div, Pi.inv_apply, Real.sqrt_inv]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_mul_div_comm, sqrt12]
      have := hsq i
      push_cast
      field_simp
    have e2 : (T s *ᵥ p) ⬝ᵥ (T s *ᵥ q) = 12 * (p ⬝ᵥ q) := by
      rw [T_mulVec, T_mulVec]
      rcases hs with rfl | rfl <;> simp [dotProduct, Fin.sum_univ_four] <;> ring
    rw [e1, e2]; push_cast; ring

end ConwaySloane
