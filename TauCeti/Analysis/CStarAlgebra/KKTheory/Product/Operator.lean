/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.KasparovCycle.Basic
public import TauCeti.Analysis.CStarAlgebra.KKTheory.Product.Connection
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.InteriorTensor
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Graded

/-!
# Product operators of Kasparov cycles

Let `c₁ = (E₁, φ₁, F₁)` be a Kasparov `(A, D)`-cycle and `c₂ = (E₂, φ₂, F₂)` a Kasparov
`(D, B)`-cycle, and put `E = E₁ ⊗_D E₂`. A *product operator* (Blackadar, Definitions 18.3.1
and 18.4.1) is an `F₂`-connection `F` on `E` such that `(E, φ₁ ⊗ 1, F)` is a Kasparov
`(A, B)`-cycle and such that `φ(a) [F₁ ⊗ 1, F] φ(a*)` is positive modulo module-compact operators
for every `a`.

## Main declarations

* `TauCeti.KasparovCycle.productGrading`, `productRepresentation`, `productLeftOperator`: the
  grading `S₁ ⊗ S₂`, the representation `φ₁ ⊗ 1` and the operator `F₁ ⊗ 1` on `E₁ ⊗_D E₂`.
* `TauCeti.KasparovCycle.IsProductOperator`: product operators.
* `TauCeti.KasparovCycle.product`: the Kasparov cycle of a product operator.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Sections 18.3 and 18.4.
* Georges Skandalis, *Some remarks on Kasparov theory*, J. Funct. Anal. 56 (1984), 337–347.
-/

public section

open CStarModule MulOpposite TauCeti.AdjointableMap TauCeti.InteriorTensorProduct

namespace TauCeti.KasparovCycle

variable {A D B E₁ E₂ : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {γA : StarGrading A} {γD : StarGrading D} {γB : StarGrading B}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Dᵐᵒᵖ E₁] [CStarModule Dᵐᵒᵖ E₁]
  [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
  [CompleteSpace E₂]
  (c₁ : KasparovCycle γA γD.op E₁) (c₂ : KasparovCycle γD γB.op E₂)

variable (E₁) in
/-- The module `E₁ ⊗_D E₂` of a product of Kasparov cycles. -/
abbrev ProductModule : Type _ := InteriorTensorProduct E₁ c₂.rep

/-- The grading of `E₁ ⊗_D E₂`. -/
@[expose] noncomputable def productGrading : CStarModuleGrading γB.op (ProductModule E₁ c₂) :=
  InteriorTensorProduct.grading c₁.grading c₂.grading c₂.grading_rep_apply

/-- The representation `a ↦ φ₁ a ⊗ 1` of `A` on `E₁ ⊗_D E₂`. -/
@[expose] noncomputable def productRepresentation :
    A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) :=
  (rTensorStarAlgHom E₁ c₂.rep).toNonUnitalStarAlgHom.comp c₁.rep

omit [CompleteSpace E₂] in
@[simp]
theorem productRepresentation_apply (a : A) :
    productRepresentation c₁ c₂ a = rTensor c₂.rep (c₁.rep a) := by
  simp [productRepresentation]

/-- The operator `F₁ ⊗ 1` on `E₁ ⊗_D E₂`. -/
@[expose] noncomputable def productLeftOperator :
    AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) :=
  rTensor c₂.rep c₁.op

/-- A **product operator** for the Kasparov cycles `c₁` and `c₂` (Blackadar, Definitions 18.3.1
and 18.4.1): an `F₂`-connection `F` on `E₁ ⊗_D E₂` such that `(E₁ ⊗_D E₂, φ₁ ⊗ 1, F)` is a
Kasparov cycle and `φ(a) [F₁ ⊗ 1, F] φ(a*)` is positive modulo module-compact operators. -/
structure IsProductOperator
    (F : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) : Prop where
  /-- `F` is an `F₂`-connection. -/
  isConnection : IsConnection c₂.rep c₁.grading c₂.op F
  /-- `F` is odd. -/
  op_mem_odd : F ∈ (productGrading c₁ c₂).operatorGrading.odd
  /-- The graded commutators of `F` with the representation are compact. -/
  op_mul_rep_sub_mem : ∀ a,
    F * productRepresentation c₁ c₂ a - productRepresentation c₁ c₂ (γA a) * F ∈
      compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  /-- `F` squares to one modulo compact operators on the representation. -/
  op_mul_self_sub_one_mul_rep_mem : ∀ a, (F * F - 1) * productRepresentation c₁ c₂ a ∈
    compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  /-- `F` is self-adjoint modulo compact operators on the representation. -/
  op_sub_star_mul_rep_mem : ∀ a, (F - star F) * productRepresentation c₁ c₂ a ∈
    compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  /-- The graded commutator of `F₁ ⊗ 1` and `F` is positive modulo compact operators on the
  representation. -/
  exists_nonneg : ∀ a, ∃ k ∈ compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂),
    0 ≤ productRepresentation c₁ c₂ a *
      (productLeftOperator c₁ c₂ * F + F * productLeftOperator c₁ c₂) *
        productRepresentation c₁ c₂ (star a) + k

variable {c₁ c₂}

/-- The Kasparov `(A, B)`-cycle `(E₁ ⊗_D E₂, φ₁ ⊗ 1, F)` of a product operator `F`. -/
@[expose] noncomputable def product
    {F : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
    (h : IsProductOperator c₁ c₂ F) : KasparovCycle γA γB.op (ProductModule E₁ c₂) where
  grading := productGrading c₁ c₂
  rep := productRepresentation c₁ c₂
  op := F
  isCountablyGenerated := c₁.isCountablyGenerated.interiorTensorProduct c₂.isCountablyGenerated
  isGradedHom_rep := StarGrading.isGradedHom_iff.2 fun a ↦ by
    simp [productGrading, productRepresentation, c₁.isGradedHom_rep.map_apply]
  op_mem_odd := h.op_mem_odd
  op_mul_rep_sub_mem := h.op_mul_rep_sub_mem
  op_mul_self_sub_one_mul_rep_mem := h.op_mul_self_sub_one_mul_rep_mem
  op_sub_star_mul_rep_mem := h.op_sub_star_mul_rep_mem

end TauCeti.KasparovCycle
