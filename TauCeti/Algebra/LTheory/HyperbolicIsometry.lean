/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.QuadraticRel.Basic
public import TauCeti.Algebra.LTheory.Simple.GL
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Simple isometries of the hyperbolic quadratic form

Let `R` be a ring with involution, `ε = ±1` and `X ⊆ K₁(R)` a decoration. The hyperbolic split
`ε`-quadratic form on the based free module `Rⁿ ⊕ Rⁿ` of row vectors is `(0 1; 0 0)`. A matrix
`α` is an isometry of it when `α (0 1; 0 0) αᴴ` represents the same split form, and it is
`X`-simple when its class in `K₁(R)` lies in `X`. The `X`-simple isometries form Wall's simple
unitary group. This file constructs it, together with its basic elements and operations: block
diagonal and unipotent isometries, the swap of the two summands, the change of signs, orthogonal
sums, relabelling, and the subgroup preserving the standard lagrangian `Rⁿ ⊕ 0` with a simple
change of basis.

## Main definitions

* `TauCeti.hyperbolicIsometryGroup`: the `X`-simple isometries of the hyperbolic form.
* `TauCeti.HyperbolicIsometry.levi`, `TauCeti.HyperbolicIsometry.lower`,
  `TauCeti.HyperbolicIsometry.upper`, `TauCeti.HyperbolicIsometry.swap`: the basic isometries.
* `TauCeti.HyperbolicIsometry.sum`: the orthogonal sum of two isometries.
* `TauCeti.HyperbolicIsometry.signConj`: conjugation by the change of signs `diag(1, -1)`.
* `TauCeti.HyperbolicIsometry.reindex`: relabelling the basis.
* `TauCeti.lagrangianStabilizer`: the isometries preserving the standard lagrangian.

## Main results

* `TauCeti.HyperbolicIsometry.coe_inv`: the inverse of an isometry `(a b; c d)` is
  `(dᴴ εbᴴ; εcᴴ aᴴ)`.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §6.
* A. Ranicki, *Algebraic and Geometric Surgery* (2002), §12.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R] [StarRing R] {ε : ℤˣ} {X : Decoration R}
  {m n k : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k]

variable (ε X n) in
/-- The group of `X`-simple isometries of the hyperbolic split `ε`-quadratic form
`(0 1; 0 0)` on `Rⁿ ⊕ Rⁿ`. -/
def hyperbolicIsometryGroup : Subgroup (GL (n ⊕ n) R) where
  carrier := {α | QuadraticRel ε
    ((α : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 * (α : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ)
    (fromBlocks 0 1 0 0) ∧ α ∈ X.simpleGL (n ⊕ n)}
  one_mem' := ⟨by simp [QuadraticRel.refl], one_mem _⟩
  mul_mem' {α β} hα hβ := by
    refine ⟨?_, mul_mem hα.2 hβ.2⟩
    rw [Units.val_mul, conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using
      (hβ.1.mul_mul_conjTranspose (α : Matrix (n ⊕ n) (n ⊕ n) R)).trans hα.1
  inv_mem' {α} hα := by
    refine ⟨?_, inv_mem hα.2⟩
    have h := hα.1.mul_mul_conjTranspose ((α⁻¹ : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)
    have e : ((α⁻¹ : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) *
        ((α : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
          (α : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ) *
        ((α⁻¹ : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ = fromBlocks 0 1 0 0 := by
      have e' : ∀ J : Matrix (n ⊕ n) (n ⊕ n) R,
          ((α⁻¹ : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) *
            ((α : Matrix (n ⊕ n) (n ⊕ n) R) * J * (α : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ) *
            ((α⁻¹ : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ =
          (((α⁻¹ : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) *
              (α : Matrix (n ⊕ n) (n ⊕ n) R)) * J *
            (((α⁻¹ : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) *
              (α : Matrix (n ⊕ n) (n ⊕ n) R))ᴴ := fun J => by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [e', Units.inv_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [e] at h
    exact h.symm

/-- Membership in the group of simple isometries. -/
theorem mem_hyperbolicIsometryGroup_iff {α : GL (n ⊕ n) R} :
    α ∈ hyperbolicIsometryGroup ε X n ↔
      QuadraticRel ε
          ((α : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
            (α : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ)
          (fromBlocks 0 1 0 0) ∧
        α ∈ X.simpleGL (n ⊕ n) :=
  Iff.rfl

/-- On the basis `Fin (r + r)`, the simple isometries are those of the hyperbolic split form
`TauCeti.hyperbolicMatrix`. -/
theorem mem_hyperbolicIsometryGroup_iff_hyperbolicMatrix {r : ℕ}
    {α : GL (Fin r ⊕ Fin r) R} :
    α ∈ hyperbolicIsometryGroup ε X (Fin r) ↔
      QuadraticRel ε
          ((finSumFinEquiv.reindexGL R α : Matrix (Fin (r + r)) (Fin (r + r)) R) *
            hyperbolicMatrix R r *
            (finSumFinEquiv.reindexGL R α : Matrix (Fin (r + r)) (Fin (r + r)) R)ᴴ)
          (hyperbolicMatrix R r) ∧
        finSumFinEquiv.reindexGL R α ∈ X.simpleGL (Fin (r + r)) := by
  rw [mem_hyperbolicIsometryGroup_iff, X.reindexGL_mem_simpleGL_iff,
    hyperbolicMatrix_eq_submatrix, Equiv.coe_reindexGL, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv]
  refine and_congr_left fun _ => ⟨fun h => h.submatrix _, fun h => ?_⟩
  simpa using h.submatrix (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r + r))

namespace HyperbolicIsometry

/-- A simple isometry preserves the hyperbolic split form. -/
theorem quadraticRel (α : hyperbolicIsometryGroup ε X n) :
    QuadraticRel ε
      (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
        ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ)
      (fromBlocks 0 1 0 0) :=
  α.property.1

/-- The matrix of a simple isometry is simple. -/
theorem mem_simpleGL (α : hyperbolicIsometryGroup ε X n) :
    (α : GL (n ⊕ n) R) ∈ X.simpleGL (n ⊕ n) :=
  α.property.2

/-- A simple isometry preserves the symmetrization `(0 1; ε 0)` of the hyperbolic form. -/
theorem mul_symmetrization_mul_conjTranspose (α : hyperbolicIsometryGroup ε X n) :
    ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) *
          fromBlocks 0 (1 : Matrix n n R) ((ε : ℤ) • (1 : Matrix n n R)) 0 *
        ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ =
      fromBlocks 0 (1 : Matrix n n R) ((ε : ℤ) • (1 : Matrix n n R)) 0 := by
  have hs : fromBlocks (0 : Matrix n n R) (1 : Matrix n n R) ((ε : ℤ) • (1 : Matrix n n R)) 0 =
      fromBlocks 0 1 0 0 + (ε : ℤ) • (fromBlocks (0 : Matrix n n R) 1 0 0)ᴴ := by
    simp [fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
  rw [hs, mul_add_zsmul_conjTranspose_mul_conjTranspose]
  exact α.property.1.add_zsmul_conjTranspose_eq

/-- The quadratic refinement of the hyperbolic form vanishes on the based lagrangian of a simple
isometry `(a b; c d)`: the matrix `a bᴴ` represents the zero form. -/
theorem quadraticRel_toBlocks₁₁_mul (α : hyperbolicIsometryGroup ε X n) :
    QuadraticRel ε 0
      (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ *
        (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂)ᴴ) := by
  have h := α.property.1.submatrix (Sum.inl : n → n ⊕ n)
  have e1 : (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
      ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ).submatrix (Sum.inl : n → n ⊕ n)
        Sum.inl =
      ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ *
        (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂)ᴴ := by
    conv_lhs => rw [← fromBlocks_toBlocks ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    ext i j
    simp
  have e2 : (fromBlocks 0 1 0 0 : Matrix (n ⊕ n) (n ⊕ n) R).submatrix (Sum.inl : n → n ⊕ n)
      Sum.inl = 0 := by
    ext i j
    rfl
  rw [e1, e2] at h
  exact h.symm

/-- The inverse of a simple isometry `(a b; c d)` is `(dᴴ εbᴴ; εcᴴ aᴴ)`. -/
theorem coe_inv (α : hyperbolicIsometryGroup ε X n) :
    (((α : GL (n ⊕ n) R)⁻¹ : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂)ᴴ
        ((ε : ℤ) • (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂)ᴴ)
        ((ε : ℤ) • (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁)ᴴ)
        (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁)ᴴ := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  have h := mul_symmetrization_mul_conjTranspose α
  have hS : fromBlocks (0 : Matrix n n R) (1 : Matrix n n R) ((ε : ℤ) • (1 : Matrix n n R)) 0 *
      fromBlocks 0 ((ε : ℤ) • (1 : Matrix n n R)) 1 0 = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [fromBlocks_multiply]
  have key : ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) *
      (fromBlocks 0 (1 : Matrix n n R) ((ε : ℤ) • (1 : Matrix n n R)) 0 *
        ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ *
          fromBlocks 0 ((ε : ℤ) • (1 : Matrix n n R)) 1 0) =
      1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS]
  refine Eq.trans (congrArg _ ?_) key
  conv_rhs => rw [← fromBlocks_toBlocks ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]

omit [StarRing R] in
/-- The permutation matrix which exchanges the two summands of `Rⁿ ⊕ Rⁿ` is `(0 1; 1 0)`. -/
theorem coe_permutationGL_sumComm :
    (permutationGL (k := R) (Equiv.sumComm n n) : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks 0 1 1 0 := by
  ext (i | i) (j | j) <;>
    simp [permutationGL_coe, PEquiv.toMatrix_apply, Matrix.one_apply, eq_comm,
      Equiv.Perm.inv_def]

/-- The matrix `(0 1; ε 0)` of the swap is simple: it is a sign times a permutation matrix. -/
private theorem mem_simpleGL_of_coe_eq_swap (u : GL (n ⊕ n) R)
    (hu : (u : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks 0 (1 : Matrix n n R) ((ε : ℤ) • (1 : Matrix n n R)) 0) :
    u ∈ X.simpleGL (n ⊕ n) := by
  have hd : (GeneralLinearGroup.scalar n (Units.map (Int.castRingHom R : ℤ →* R) ε) :
      Matrix n n R) = (ε : ℤ) • 1 := by
    change Matrix.scalar n ((Int.castRingHom R) (ε : ℤ)) = _
    rw [Int.coe_castRingHom, map_intCast, zsmul_one]
  have hu' : u = fromBlocksGL (1, GeneralLinearGroup.scalar n
        (Units.map (Int.castRingHom R : ℤ →* R) ε)) *
      permutationGL (Equiv.sumComm n n) := by
    refine Units.ext ?_
    rw [hu, Units.val_mul, coe_fromBlocksGL, coe_permutationGL_sumComm, hd]
    simp [fromBlocks_multiply]
  rw [hu']
  exact mul_mem (X.fromBlocksGL_mem_simpleGL (one_mem _) (X.scalar_intUnit_mem_simpleGL ε))
    (X.permutationGL_mem_simpleGL _)

variable (ε n) in
/-- The invertible matrix `(0 1; ε 0)`. -/
private def swapGL : GL (n ⊕ n) R where
  val := fromBlocks 0 1 ((ε : ℤ) • 1) 0
  inv := fromBlocks 0 ((ε : ℤ) • 1) 1 0
  val_inv := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [fromBlocks_multiply]
  inv_val := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [fromBlocks_multiply]

/-- The swap preserves the hyperbolic split form. -/
private theorem swapGL_mem : swapGL ε n ∈ hyperbolicIsometryGroup ε X n := by
  refine ⟨quadraticRel_def.2 ⟨fromBlocks 0 1 0 0, ?_⟩, mem_simpleGL_of_coe_eq_swap _ rfl⟩
  change _ = fromBlocks (0 : Matrix n n R) 1 ((ε : ℤ) • 1) 0 * fromBlocks 0 1 0 0 *
      (fromBlocks (0 : Matrix n n R) 1 ((ε : ℤ) • 1) 0)ᴴ + _ - _
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [fromBlocks_multiply, fromBlocks_conjTranspose, fromBlocks_add, sub_eq_add_neg,
      fromBlocks_neg]

variable (ε X n) in
/-- The swap `(0 1; ε 0)` of the two summands of the hyperbolic form. -/
def swap : hyperbolicIsometryGroup ε X n :=
  ⟨swapGL ε n, swapGL_mem⟩

/-- The matrix of the swap. -/
@[simp]
theorem coe_swap :
    ((swap ε X n : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks 0 (1 : Matrix n n R) ((ε : ℤ) • (1 : Matrix n n R)) 0 :=
  (rfl)

/-- The matrix of the inverse of the swap. -/
@[simp]
theorem coe_swap_inv :
    ((((swap ε X n : GL (n ⊕ n) R))⁻¹ : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks 0 ((ε : ℤ) • 1) 1 0 :=
  (rfl)

/-- The block diagonal isometry `(A 0; 0 (A⁻¹)ᴴ)` of a simple matrix `A`. -/
def levi (A : GL n R) (hA : A ∈ X.simpleGL n) : hyperbolicIsometryGroup ε X n :=
  ⟨fromBlocksGL (A, (star A)⁻¹), by
    refine ⟨?_, X.fromBlocksGL_mem_simpleGL hA (inv_mem (X.star_mem_simpleGL hA))⟩
    have h : (((star A)⁻¹ : GL n R) : Matrix n n R) = ((A⁻¹ : GL n R) : Matrix n n R)ᴴ := by
      rw [Units.coe_star_inv, star_eq_conjTranspose]
    rw [coe_fromBlocksGL]
    simp [h, fromBlocks_multiply, fromBlocks_conjTranspose, QuadraticRel.refl]⟩

/-- The matrix of the block diagonal isometry of `A`. -/
@[simp]
theorem coe_levi (A : GL n R) (hA : A ∈ X.simpleGL n) :
    ((levi (ε := ε) A hA : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks (A : Matrix n n R) 0 0 ((A⁻¹ : GL n R) : Matrix n n R)ᴴ := by
  change (fromBlocksGL (A, (star A)⁻¹) : Matrix (n ⊕ n) (n ⊕ n) R) = _
  rw [coe_fromBlocksGL, Units.coe_star_inv, star_eq_conjTranspose]

/-- The lower unipotent isometry `(1 0; C 1)`, for `C` representing the zero form. -/
def lower (C : Matrix n n R) (hC : QuadraticRel ε 0 C) : hyperbolicIsometryGroup ε X n :=
  ⟨lowerBlockGL C, by
    refine ⟨?_, X.lowerBlockGL_mem_simpleGL C⟩
    have h := (QuadraticRel.refl ε (fromBlocks (0 : Matrix n n R) 1 0 0)).add
      (QuadraticRel.fromBlocks (QuadraticRel.refl ε (0 : Matrix n n R)) hC)
    have e : (lowerBlockGL C : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
        (lowerBlockGL C : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ =
        fromBlocks 0 1 0 0 + fromBlocks 0 0 0 C := by
      simp [fromBlocks_multiply, fromBlocks_conjTranspose, fromBlocks_add]
    rw [fromBlocks_zero, add_zero] at h
    rw [e]
    exact h.symm⟩

/-- The matrix of the lower unipotent isometry. -/
@[simp]
theorem coe_lower (C : Matrix n n R) (hC : QuadraticRel ε 0 C) :
    ((lower (X := X) C hC : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks 1 0 C 1 :=
  coe_lowerBlockGL C

omit [Fintype n] [DecidableEq n] in
/-- The conjugate transpose of a matrix representing the zero form represents the zero form. -/
private theorem quadraticRel_zero_conjTranspose {B : Matrix n n R} (hB : QuadraticRel ε 0 B) :
    QuadraticRel ε 0 Bᴴ := by
  have hε : (ε : ℤ) * (ε : ℤ) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  obtain ⟨χ, rfl⟩ := quadraticRel_def.1 hB
  refine quadraticRel_def.2 ⟨-((ε : ℤ) • χ), ?_⟩
  simp only [zero_add, conjTranspose_sub, conjTranspose_zsmul, conjTranspose_conjTranspose,
    conjTranspose_neg, smul_neg, smul_smul, hε, one_smul]
  abel

/-- The upper unipotent isometry `(1 B; 0 1)`, for `B` representing the zero form. -/
def upper (B : Matrix n n R) (hB : QuadraticRel ε 0 B) : hyperbolicIsometryGroup ε X n :=
  ⟨upperBlockGL B, by
    refine ⟨?_, X.upperBlockGL_mem_simpleGL B⟩
    have h := (QuadraticRel.refl ε (fromBlocks (0 : Matrix n n R) 1 0 0)).add
      (QuadraticRel.fromBlocks (quadraticRel_zero_conjTranspose hB)
        (QuadraticRel.refl ε (0 : Matrix n n R)))
    have e : (upperBlockGL B : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
        (upperBlockGL B : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ =
        fromBlocks 0 1 0 0 + fromBlocks Bᴴ 0 0 0 := by
      simp [fromBlocks_multiply, fromBlocks_conjTranspose, fromBlocks_add]
    rw [fromBlocks_zero, add_zero] at h
    rw [e]
    exact h.symm⟩

/-- The matrix of the upper unipotent isometry. -/
@[simp]
theorem coe_upper (B : Matrix n n R) (hB : QuadraticRel ε 0 B) :
    ((upper (X := X) B hB : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks 1 B 0 1 :=
  coe_upperBlockGL B

variable (R n) in
/-- The change of signs `diag(1, -1)`, which negates the hyperbolic form. -/
def signGL : GL (n ⊕ n) R :=
  fromBlocksGL (1, -1)

omit [StarRing R] in
/-- The matrix of the change of signs. -/
@[simp]
theorem coe_signGL : (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) = fromBlocks 1 0 0 (-1) := by
  simp [signGL]

/-- The change of signs is simple. -/
theorem signGL_mem_simpleGL : signGL R n ∈ X.simpleGL (n ⊕ n) :=
  X.fromBlocksGL_mem_simpleGL (one_mem _) X.neg_one_mem_simpleGL

/-- Conjugating a simple isometry by the change of signs `diag(1, -1)` gives a simple
isometry: it turns `(a b; c d)` into `(a -b; -c d)`. -/
def signConj (α : hyperbolicIsometryGroup ε X n) : hyperbolicIsometryGroup ε X n :=
  ⟨signGL R n * (α : GL (n ⊕ n) R) * (signGL R n)⁻¹, by
    refine ⟨?_, mul_mem (mul_mem signGL_mem_simpleGL α.property.2) (inv_mem signGL_mem_simpleGL)⟩
    have hinv : (signGL R n)⁻¹ = signGL R n := by
      refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
      simp [fromBlocks_multiply]
    have hH : (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ =
        (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) := by
      simp [fromBlocks_conjTranspose]
    have hJ : (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
        (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) = -fromBlocks 0 1 0 0 := by
      simp [fromBlocks_multiply, fromBlocks_neg]
    have h := (α.property.1.mul_mul_conjTranspose
      (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R)).neg
    have e1 : (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) *
          ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) *
          (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
          ((signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) *
            (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ *
              (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R))) =
        -((signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) *
          (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
            ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ) *
          (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ) := by
      rw [hH]
      calc _ = (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) *
            ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) *
            ((signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
              (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R)) *
            (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ *
              (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R)) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hJ]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have e2 : -((signGL R n : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks 0 1 0 0 *
        (signGL R n : Matrix (n ⊕ n) (n ⊕ n) R)ᴴ) = fromBlocks 0 1 0 0 := by
      rw [hH, hJ, neg_neg]
    rw [e2] at h
    rw [hinv, Units.val_mul, Units.val_mul, conjTranspose_mul, conjTranspose_mul, hH, e1]
    exact h⟩

/-- The matrix of the conjugate by the change of signs. -/
theorem coe_signConj (α : hyperbolicIsometryGroup ε X n) :
    ((signConj α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁)
        (-((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂)
        (-((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁)
        (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂) := by
  have hinv : (signGL R n)⁻¹ = signGL R n := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    simp [fromBlocks_multiply]
  change (signGL R n * (α : GL (n ⊕ n) R) * (signGL R n)⁻¹ : Matrix (n ⊕ n) (n ⊕ n) R) = _
  rw [hinv]
  conv_lhs => rw [← fromBlocks_toBlocks ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)]
  simp [fromBlocks_multiply]

/-- The orthogonal sum of two simple isometries. -/
def sum : hyperbolicIsometryGroup ε X m × hyperbolicIsometryGroup ε X k →*
    hyperbolicIsometryGroup ε X (m ⊕ k) :=
  MonoidHom.codRestrict
    (((Equiv.sumSumSumComm m m k k).reindexGL R).toMonoidHom.comp
      (fromBlocksGL.comp
        ((hyperbolicIsometryGroup ε X m).subtype.prodMap
          (hyperbolicIsometryGroup ε X k).subtype)))
    _ fun p => by
      refine ⟨?_, (X.reindexGL_mem_simpleGL_iff _).2
        (X.fromBlocksGL_mem_simpleGL p.1.property.2 p.2.property.2)⟩
      have hJ : (fromBlocks (fromBlocks (0 : Matrix m m R) 1 0 0) 0 0
          (fromBlocks (0 : Matrix k k R) 1 0 0)).submatrix (Equiv.sumSumSumComm m m k k).symm
            (Equiv.sumSumSumComm m m k k).symm =
          fromBlocks (0 : Matrix (m ⊕ k) (m ⊕ k) R) 1 0 0 := by
        ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [Matrix.one_apply]
      have h := (QuadraticRel.fromBlocks p.1.property.1 p.2.property.1).submatrix
        (Equiv.sumSumSumComm m m k k).symm
      rw [hJ] at h
      refine Eq.mp (congrArg (fun M => QuadraticRel ε M _) ?_) h
      change _ = ((Equiv.sumSumSumComm m m k k).reindexGL R
          (fromBlocksGL ((p.1 : GL (m ⊕ m) R), (p.2 : GL (k ⊕ k) R))) :
            Matrix ((m ⊕ k) ⊕ (m ⊕ k)) ((m ⊕ k) ⊕ (m ⊕ k)) R) * fromBlocks 0 1 0 0 *
        ((Equiv.sumSumSumComm m m k k).reindexGL R
          (fromBlocksGL ((p.1 : GL (m ⊕ m) R), (p.2 : GL (k ⊕ k) R))) :
            Matrix ((m ⊕ k) ⊕ (m ⊕ k)) ((m ⊕ k) ⊕ (m ⊕ k)) R)ᴴ
      rw [← hJ, Equiv.coe_reindexGL, coe_fromBlocksGL, conjTranspose_submatrix,
        submatrix_mul_equiv, submatrix_mul_equiv]
      simp [fromBlocks_multiply, fromBlocks_conjTranspose]

/-- The matrix of an orthogonal sum, block by block. -/
theorem coe_sum (α : hyperbolicIsometryGroup ε X m) (β : hyperbolicIsometryGroup ε X k) :
    ((sum (α, β) : GL ((m ⊕ k) ⊕ (m ⊕ k)) R) :
        Matrix ((m ⊕ k) ⊕ (m ⊕ k)) ((m ⊕ k) ⊕ (m ⊕ k)) R) =
      fromBlocks
        (fromBlocks (((α : GL (m ⊕ m) R) : Matrix (m ⊕ m) (m ⊕ m) R).toBlocks₁₁) 0 0
          (((β : GL (k ⊕ k) R) : Matrix (k ⊕ k) (k ⊕ k) R).toBlocks₁₁))
        (fromBlocks (((α : GL (m ⊕ m) R) : Matrix (m ⊕ m) (m ⊕ m) R).toBlocks₁₂) 0 0
          (((β : GL (k ⊕ k) R) : Matrix (k ⊕ k) (k ⊕ k) R).toBlocks₁₂))
        (fromBlocks (((α : GL (m ⊕ m) R) : Matrix (m ⊕ m) (m ⊕ m) R).toBlocks₂₁) 0 0
          (((β : GL (k ⊕ k) R) : Matrix (k ⊕ k) (k ⊕ k) R).toBlocks₂₁))
        (fromBlocks (((α : GL (m ⊕ m) R) : Matrix (m ⊕ m) (m ⊕ m) R).toBlocks₂₂) 0 0
          (((β : GL (k ⊕ k) R) : Matrix (k ⊕ k) (k ⊕ k) R).toBlocks₂₂)) := by
  change ((Equiv.sumSumSumComm m m k k).reindexGL R
    (fromBlocksGL ((α : GL (m ⊕ m) R), (β : GL (k ⊕ k) R))) :
      Matrix ((m ⊕ k) ⊕ (m ⊕ k)) ((m ⊕ k) ⊕ (m ⊕ k)) R) = _
  rw [Equiv.coe_reindexGL, coe_fromBlocksGL]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁,
    toBlocks₂₂]

/-- Relabelling the basis of a simple isometry. -/
def reindex (e : m ≃ k) : hyperbolicIsometryGroup ε X m →* hyperbolicIsometryGroup ε X k :=
  MonoidHom.codRestrict
    (((e.sumCongr e).reindexGL R).toMonoidHom.comp (hyperbolicIsometryGroup ε X m).subtype)
    _ fun α => by
      refine ⟨?_, (X.reindexGL_mem_simpleGL_iff _).2 α.property.2⟩
      have hJ : (fromBlocks (0 : Matrix m m R) 1 0 0).submatrix (e.sumCongr e).symm
          (e.sumCongr e).symm = fromBlocks (0 : Matrix k k R) 1 0 0 := by
        ext (i | i) (j | j) <;> simp [Matrix.one_apply]
      have h := α.property.1.submatrix (e.sumCongr e).symm
      rw [hJ] at h
      refine Eq.mp (congrArg (fun M => QuadraticRel ε M _) ?_) h
      change _ = ((e.sumCongr e).reindexGL R (α : GL (m ⊕ m) R) : Matrix (k ⊕ k) (k ⊕ k) R) *
        fromBlocks 0 1 0 0 *
        ((e.sumCongr e).reindexGL R (α : GL (m ⊕ m) R) : Matrix (k ⊕ k) (k ⊕ k) R)ᴴ
      rw [← hJ, Equiv.coe_reindexGL, conjTranspose_submatrix, submatrix_mul_equiv,
        submatrix_mul_equiv]

/-- The matrix of a relabelled isometry. -/
@[simp]
theorem coe_reindex (e : m ≃ k) (α : hyperbolicIsometryGroup ε X m) :
    ((reindex e α : GL (k ⊕ k) R) : Matrix (k ⊕ k) (k ⊕ k) R) =
      ((α : GL (m ⊕ m) R) : Matrix (m ⊕ m) (m ⊕ m) R).submatrix (e.sumCongr e).symm
        (e.sumCongr e).symm :=
  Equiv.coe_reindexGL (e.sumCongr e) R _

/-- Relabelling along the identity does nothing. -/
@[simp]
theorem reindex_refl (α : hyperbolicIsometryGroup ε X m) : reindex (Equiv.refl m) α = α := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_reindex, Equiv.sumCongr_refl]
  rfl

/-- Successive relabellings compose. -/
@[simp]
theorem reindex_reindex {l : Type*} [Fintype l] [DecidableEq l] (e : m ≃ k) (f : k ≃ l)
    (α : hyperbolicIsometryGroup ε X m) : reindex f (reindex e α) = reindex (e.trans f) α := by
  refine Subtype.ext (Units.ext ?_)
  simp only [coe_reindex, submatrix_submatrix]
  ext (i | i) (j | j) <;> rfl

end HyperbolicIsometry

open HyperbolicIsometry

variable (ε X n) in
/-- The simple isometries which preserve the standard lagrangian `Rⁿ ⊕ 0` and change its basis
by a simple matrix. -/
def lagrangianStabilizer : Subgroup (hyperbolicIsometryGroup ε X n) where
  carrier := {α |
    (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ = 0) ∧
      ∃ A ∈ X.simpleGL n,
        ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ = (A : Matrix n n R)}
  one_mem' := ⟨by simp [← fromBlocks_one], 1, one_mem _, by simp [← fromBlocks_one]⟩
  mul_mem' {α β} hα hβ := by
    obtain ⟨hα0, A, hA, hA'⟩ := hα
    obtain ⟨hβ0, B, hB, hB'⟩ := hβ
    have h : (((α * β : hyperbolicIsometryGroup ε X n) : GL (n ⊕ n) R) :
        Matrix (n ⊕ n) (n ⊕ n) R) =
        ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) *
          ((β : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R) := rfl
    rw [← fromBlocks_toBlocks ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R),
      ← fromBlocks_toBlocks ((β : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R), hα0, hβ0, hA',
      hB', fromBlocks_multiply] at h
    refine ⟨?_, A * B, mul_mem hA hB, ?_⟩
    · rw [h, toBlocks_fromBlocks₁₂]
      simp
    · rw [h, toBlocks_fromBlocks₁₁]
      simp
  inv_mem' {α} hα := by
    obtain ⟨hα0, A, hA, hA'⟩ := hα
    have h : ((((α⁻¹ : hyperbolicIsometryGroup ε X n)) : GL (n ⊕ n) R) :
        Matrix (n ⊕ n) (n ⊕ n) R) = _ := coe_inv α
    have h1 := Units.mul_inv (α : GL (n ⊕ n) R)
    rw [coe_inv α] at h1
    conv_lhs at h1 => arg 1; rw [← fromBlocks_toBlocks
      ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R)]
    rw [hα0, hA', fromBlocks_multiply, ← fromBlocks_one] at h1
    have h2 := (fromBlocks_inj.1 h1).1
    rw [Matrix.zero_mul, add_zero] at h2
    have h3 : ((((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂)ᴴ) =
        ((A⁻¹ : GL n R) : Matrix n n R) := (Units.inv_eq_of_mul_eq_one_right h2).symm
    refine ⟨?_, A⁻¹, inv_mem hA, ?_⟩
    · rw [h, toBlocks_fromBlocks₁₂, hα0, conjTranspose_zero, smul_zero]
    · rw [h, toBlocks_fromBlocks₁₁, h3]

/-- Membership in the stabilizer of the standard lagrangian. -/
theorem mem_lagrangianStabilizer_iff {α : hyperbolicIsometryGroup ε X n} :
    α ∈ lagrangianStabilizer ε X n ↔
      (((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ = 0) ∧
        ∃ A ∈ X.simpleGL n,
          ((α : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ = (A : Matrix n n R) :=
  Iff.rfl

namespace HyperbolicIsometry

/-- Block diagonal isometries preserve the standard lagrangian. -/
theorem levi_mem_lagrangianStabilizer (A : GL n R) (hA : A ∈ X.simpleGL n) :
    (levi A hA : hyperbolicIsometryGroup ε X n) ∈ lagrangianStabilizer ε X n :=
  ⟨by rw [coe_levi, toBlocks_fromBlocks₁₂], A, hA, by rw [coe_levi, toBlocks_fromBlocks₁₁]⟩

/-- Lower unipotent isometries preserve the standard lagrangian. -/
theorem lower_mem_lagrangianStabilizer (C : Matrix n n R) (hC : QuadraticRel ε 0 C) :
    (lower C hC : hyperbolicIsometryGroup ε X n) ∈ lagrangianStabilizer ε X n :=
  ⟨by rw [coe_lower, toBlocks_fromBlocks₁₂], 1, one_mem _,
    by rw [coe_lower, toBlocks_fromBlocks₁₁, Units.val_one]⟩

/-- Relabelling preserves the stabilizer of the standard lagrangian. -/
theorem reindex_mem_lagrangianStabilizer (e : m ≃ k) {α : hyperbolicIsometryGroup ε X m}
    (hα : α ∈ lagrangianStabilizer ε X m) : reindex e α ∈ lagrangianStabilizer ε X k := by
  obtain ⟨h0, A, hA, hA'⟩ := hα
  refine ⟨?_, e.reindexGL R A, (X.reindexGL_mem_simpleGL_iff _).2 hA, ?_⟩
  · ext i j
    have := congrFun₂ h0 (e.symm i) (e.symm j)
    simpa [toBlocks₁₂] using this
  · ext i j
    have := congrFun₂ hA' (e.symm i) (e.symm j)
    simpa [toBlocks₁₁] using this

/-- Relabelling an orthogonal sum relabels its two summands. -/
theorem sum_reindex {l p : Type*} [Fintype l] [DecidableEq l] [Fintype p] [DecidableEq p]
    (e : m ≃ l) (f : k ≃ p) (α : hyperbolicIsometryGroup ε X m)
    (β : hyperbolicIsometryGroup ε X k) :
    sum (reindex e α, reindex f β) = reindex (e.sumCongr f) (sum (α, β)) := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_reindex, coe_sum, coe_sum, coe_reindex, coe_reindex]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl

/-- The orthogonal sum is commutative up to relabelling. -/
theorem reindex_sumComm_sum (α : hyperbolicIsometryGroup ε X m)
    (β : hyperbolicIsometryGroup ε X k) :
    reindex (Equiv.sumComm m k) (sum (α, β)) = sum (β, α) := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_reindex, coe_sum, coe_sum]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl

/-- The orthogonal sum is associative up to relabelling. -/
theorem reindex_sumAssoc_sum {l : Type*} [Fintype l] [DecidableEq l]
    (α : hyperbolicIsometryGroup ε X m) (β : hyperbolicIsometryGroup ε X k)
    (γ : hyperbolicIsometryGroup ε X l) :
    reindex (Equiv.sumAssoc m k l) (sum (sum (α, β), γ)) = sum (α, sum (β, γ)) := by
  refine Subtype.ext (Units.ext ?_)
  simp only [coe_reindex, coe_sum, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  ext ((i | i | i) | (i | i | i)) ((j | j | j) | (j | j | j)) <;> rfl

/-- The orthogonal sum of two swaps is the swap. -/
theorem sum_swap : sum (swap ε X m, swap ε X k) = swap ε X (m ⊕ k) := by
  refine Subtype.ext (Units.ext ?_)
  simp only [coe_sum, coe_swap, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [Matrix.one_apply]

/-- Relabelling the swap gives the swap. -/
@[simp]
theorem reindex_swap (e : m ≃ k) : reindex e (swap ε X m) = swap ε X k := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_reindex, coe_swap, coe_swap]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Relabelling by a permutation is conjugation by the block diagonal isometry of its
permutation matrix. -/
theorem reindex_perm (σ : Equiv.Perm n) (α : hyperbolicIsometryGroup ε X n) :
    reindex σ α =
      levi (permutationGL σ) (X.permutationGL_mem_simpleGL σ) * α *
        (levi (permutationGL σ) (X.permutationGL_mem_simpleGL σ))⁻¹ := by
  have h : ((levi (ε := ε) (X := X) (permutationGL σ) (X.permutationGL_mem_simpleGL σ) :
      hyperbolicIsometryGroup ε X n) : GL (n ⊕ n) R) =
      permutationGL (Equiv.sumCongr σ σ) := by
    refine Units.ext ?_
    have hH : (((permutationGL (k := R) σ)⁻¹ : GL n R) : Matrix n n R)ᴴ =
        (permutationGL (k := R) σ : Matrix n n R) := by
      rw [← map_inv, permutationGL_coe, permutationGL_coe, conjTranspose_permMatrix, inv_inv]
    rw [coe_levi, hH]
    ext (i | i) (j | j) <;>
      simp [permutationGL_coe, PEquiv.toMatrix_apply, Equiv.Perm.inv_def]
  refine Subtype.ext ?_
  change (σ.sumCongr σ).reindexGL R (α : GL (n ⊕ n) R) = _
  rw [← permutationGL_mul_mul_inv, ← h]
  rfl

end HyperbolicIsometry

end TauCeti
