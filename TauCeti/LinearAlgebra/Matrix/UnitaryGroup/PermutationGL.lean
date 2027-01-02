/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Unitary permutation matrices as invertible matrices

A permutation is embedded in the unitary group by `Matrix.permutationUnitary` and in the general
linear group by `TauCeti.permutationGL`. This file records that the two embeddings agree once a
unitary matrix is viewed as an invertible matrix via `Unitary.toUnits`
(`TauCeti.toUnits_permutationUnitary`). It is kept apart from both definitions so that the basic
unitary-group file does not import the diagonal-normalizer theory where `permutationGL` lives.
Congruence by a permutation matrix relabels both indices
(`TauCeti.coe_permutationGL_mul_mul_conjTranspose`).

## Main results

* `TauCeti.toUnits_permutationUnitary`: as an invertible matrix, `Matrix.permutationUnitary σ`
  is `TauCeti.permutationGL σ`.
* `TauCeti.permutationGL_mem_unitarySubgroup`: permutation matrices lie in the unitary subgroup
  of the general linear group.
* `TauCeti.coe_permutationGL_mul_mul_conjTranspose`: `P_σ M P_σᴴ = M.submatrix σ.symm σ.symm`.
-/

public section

namespace TauCeti

open Matrix

/-- As an invertible matrix, the unitary permutation matrix of a permutation is its permutation
matrix in the general linear group. -/
@[simp]
theorem toUnits_permutationUnitary {R : Type*} [CommRing R] [StarRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) :
    Unitary.toUnits (permutationUnitary (R := R) σ) = permutationGL σ :=
  Units.ext <| by rw [Unitary.val_toUnits_apply, permutationGL_coe, coe_permutationUnitary]

/-- A permutation matrix lies in the unitary subgroup of the general linear group; over a ring
with trivial star, such as `ℝ`, this is the orthogonal group. -/
theorem permutationGL_mem_unitarySubgroup {R : Type*} [Semiring R] [StarRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    permutationGL σ ∈ unitarySubgroup (GL ι R) := by
  simp [mem_unitarySubgroup_iff, Units.unitary_eq, Unitary.mem_iff, star_eq_conjTranspose,
    conjTranspose_permMatrix, ← permMatrix_mul]

/-- **Congruence by a permutation matrix relabels both indices**:
`P_σ M P_σᴴ = M.submatrix σ.symm σ.symm` for `P_σ = permutationGL σ`. -/
theorem coe_permutationGL_mul_mul_conjTranspose {R : Type*} [Semiring R] [StarRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (M : Matrix ι ι R) :
    ((permutationGL σ : GL ι R) : Matrix ι ι R) * M * ((permutationGL σ : GL ι R) : Matrix ι ι R)ᴴ =
      M.submatrix σ.symm σ.symm := by
  rw [permutationGL_coe, conjTranspose_permMatrix, inv_inv, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix, Function.comp_id, Function.id_comp,
    Equiv.Perm.inv_def]

end TauCeti
