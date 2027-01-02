/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.GenusCharacter.PrimeDiscriminant
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reflection
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.Dirichlet
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.Data.Int.DivMod
import TauCeti.Data.ZMod.Units

/-!
# Genus characters attached to fundamental divisors

A product of prime-discriminant characters defines a genus character for forms whose
discriminant is the product of those factors and a cofactor congruent to `0` or `1` modulo four,
provided at most one factor is even. Its value on a form is the character at any represented
integer coprime to the product. It vanishes precisely when the content obstructs such a
representation. This applies to imprimitive forms and to square or zero discriminants.
Invertible substitutions preserve the character, and scaling a form multiplies its character by
the character of the scalar.

`binaryFormGenusChar` gives a total integer-valued character with the same evaluation rule on
that domain. Its definition gives precedence to a represented value with character `1`.

A fundamental discriminant `d` also has a genus character indexed by `d` itself rather than by a
factorization: the form character `BinaryQuadraticForm.genusChar (fundamentalDiscriminantChar d hd)`
of the Kronecker character `(d / ·)` modulo `|d|`. On a form of discriminant `d * e` with
`e ≡ 0, 1 (mod 4)` it is `(d / r)` at every represented integer `r` coprime to `d`
(`genusChar_fundamentalDiscriminantChar_eq_kroneckerSym`). Such an `r` exists exactly when the
content of the form is coprime to `d` (`BinaryQuadraticForm.exists_isCoprime_eval_iff`), and
otherwise the character is `0` (`BinaryQuadraticForm.genusChar_eq_zero_iff_not_isCoprime_content`).
It is invariant under proper changes of variables
(`BinaryQuadraticForm.IsGenusChar.genusChar_smul`). This is the genus character that Duke,
Imamoglu and Tóth use to weight their twisted traces. For every factorization `t` of `d` into
prime discriminants, the total character `binaryFormGenusChar t` agrees with it
(`binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar`), on every form of discriminant
`d * e`: definite or indefinite, primitive or not, of square or nonsquare discriminant.

## Main results

* `isGenusChar_genusChar`: the bundled product character is a genus character on the
  fundamental-divisor domain.
* `binaryFormGenusChar_eq_binaryQuadraticFormGenusChar`: comparison of the total character
  with the bundled form character.
* `binaryFormGenusChar_eq_of_represents`: evaluation at any coprime represented integer.
* `binaryFormGenusChar_eq_zero_iff`: the content criterion for prime-discriminant indices.
* `binaryFormGenusChar_eq_zero_iff_of_prod_ne_zero`: the criterion for any nonzero product.
* `binaryFormGenusChar_principalForm`: the character is `1` on every principal form.
* `binaryFormGenusChar_congr_of_exists_eval_iff`: forms representing the same integers have
  the same total character, without restrictions on the indices.
* `binaryFormGenusChar_smul`, `binaryFormGenusChar_reflected`, and `binaryFormGenusChar_smul'`:
  proper invariance, reflection invariance, and the scaling law.
* `isGenusChar_fundamentalDiscriminantChar`: the Kronecker character of a fundamental
  discriminant `d` is a genus character of discriminant `d * e` for `e ≡ 0, 1 (mod 4)`.
* `genusChar_fundamentalDiscriminantChar_eq_kroneckerSym`: its form character is the Kronecker
  symbol at any coprime represented integer.
* `binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar`: the total character of a
  factorization of a fundamental discriminant is the Kronecker form character.

## References

* B. Gross, W. Kohnen, and D. Zagier, *Heegner points and derivatives of L-series. II*,
  Ch. I §2, pp. 508–509.
* W. Duke, Ö. Imamoglu, and Á. Tóth, *Geometric invariants for real quadratic fields*,
  Ann. of Math. 184 (2016), §9, p. 978.
-/

public section

open scoped MatrixGroups

namespace TauCeti.Multiquadratic

open BinaryQuadraticForm

/-- The product of the characters of the prime discriminants in `t` is a genus character
for a form of discriminant `(∏ P ∈ t, P) * e` if at most one factor is even and the cofactor
`e` is a discriminant modulo four. -/
theorem isGenusChar_genusChar {t : Finset ℤ}
    (ht : ∀ P ∈ t, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ t, ∀ P' ∈ t, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    {e : ℤ} (he : e % 4 = 0 ∨ e % 4 = 1) :
    IsGenusChar ((∏ P ∈ t, P) * e) (genusChar t ht) := by
  rw [isGenusChar_iff]
  intro x y hunit
  have hcop : IsCoprime ((principalForm ((∏ P ∈ t, P) * e)).eval x y) (∏ P ∈ t, P) := by
    exact (ZMod.isUnit_intCast_natAbs_iff_isCoprime _ _).mp hunit
  rw [genusChar_apply_int, genusCharFun_def]
  refine Finset.prod_eq_one fun P hP => ?_
  have hfactor : (∏ P' ∈ t, P') * e = P * ((∏ P' ∈ t.erase P, P') * e) := by
    rw [← mul_assoc, Finset.mul_prod_erase t (fun n => n) hP]
  have hmod : ((∏ P' ∈ t, P') * e) % 4 = 0 ∨ ((∏ P' ∈ t, P') * e) % 4 = 1 := by
    have hδ : (∏ P' ∈ t, P') % 4 = 0 ∨ (∏ P' ∈ t, P') % 4 = 1 :=
      (isFundamentalDiscr_prod (D := id) ht (Set.injOn_id _) heven).emod_four_eq_zero_or_one
    rw [Int.mul_emod]
    rcases hδ with hδ | hδ <;> rcases he with he | he <;> norm_num [hδ, he]
  rw [hfactor] at hmod ⊢
  refine primeDiscriminantCharFun_principalForm_eq_one (ht P hP) ?_ hmod x y ?_
  · intro hPe
    have hrest : (∏ P' ∈ t.erase P, P') % 4 = 1 :=
      prod_erase_primeDiscriminant_mod_four_eq_one ht heven hP hPe
    rwa [Int.mul_emod, hrest, one_mul, Int.emod_emod]
  · rw [← hfactor]
    exact hcop.of_prod_right _ hP

/-- The form character associated to `t` is `1` if the form represents an integer coprime to
the product with character `1`, `-1` if it represents a coprime integer but none with character
`1`, and `0` if it represents no coprime integer. -/
noncomputable def binaryFormGenusChar (t : Finset ℤ) (Q : BinaryQuadraticForm ℤ) : ℤ := by
  classical
  exact if ∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ t, P) ∧ genusCharFun t (Q.eval x y) = 1 then 1
    else if ∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ t, P) then -1 else 0

open scoped Classical in
/-- The three branches of the total form character, expressed through represented integers. -/
theorem binaryFormGenusChar_def (t : Finset ℤ) (Q : BinaryQuadraticForm ℤ) :
    binaryFormGenusChar t Q =
      if ∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ t, P) ∧ genusCharFun t (Q.eval x y) = 1 then 1
      else if ∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ t, P) then -1 else 0 := by
  rfl

/-- The total form character is `1` exactly when the form represents an integer coprime to
the product of the indices whose character is `1`. -/
theorem binaryFormGenusChar_eq_one_iff (t : Finset ℤ) (Q : BinaryQuadraticForm ℤ) :
    binaryFormGenusChar t Q = 1 ↔
      ∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ t, P) ∧
        genusCharFun t (Q.eval x y) = 1 := by
  classical
  rw [binaryFormGenusChar_def]
  split_ifs <;> simp_all

/-- The total form character is `-1` exactly when the form represents an integer coprime
to the product of the indices but no such represented integer has character `1`. -/
theorem binaryFormGenusChar_eq_neg_one_iff (t : Finset ℤ) (Q : BinaryQuadraticForm ℤ) :
    binaryFormGenusChar t Q = -1 ↔
      (∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ t, P)) ∧
        ¬ ∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ t, P) ∧
          genusCharFun t (Q.eval x y) = 1 := by
  classical
  rw [binaryFormGenusChar_def]
  split_ifs <;> simp_all

/-- The total form character takes only the values `1`, `-1`, and `0`. -/
theorem binaryFormGenusChar_eq_one_or_eq_neg_one_or_eq_zero
    (t : Finset ℤ) (Q : BinaryQuadraticForm ℤ) :
    binaryFormGenusChar t Q = 1 ∨ binaryFormGenusChar t Q = -1 ∨
      binaryFormGenusChar t Q = 0 := by
  classical
  rw [binaryFormGenusChar_def]
  split_ifs <;> simp

grind_pattern binaryFormGenusChar_eq_one_or_eq_neg_one_or_eq_zero => binaryFormGenusChar t Q

/-- The total form character vanishes exactly when there is no represented integer coprime
to the product of the indices. -/
theorem binaryFormGenusChar_eq_zero_iff_not_exists (t : Finset ℤ) (Q : BinaryQuadraticForm ℤ) :
    binaryFormGenusChar t Q = 0 ↔ ¬ ∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ t, P) := by
  classical
  rw [binaryFormGenusChar_def]
  split_ifs with hpos hcop
  · obtain ⟨x, y, h, -⟩ := hpos
    have hex : ∃ u v, IsCoprime (Q.eval u v) (∏ P ∈ t, P) := ⟨x, y, h⟩
    simp [hex]
  · simp [hcop]
  · simp [hcop]

/-- For a nonzero product of indices the total form character vanishes exactly when the
content and that product have a common nonunit factor. -/
theorem binaryFormGenusChar_eq_zero_iff_of_prod_ne_zero {t : Finset ℤ}
    (hprod : (∏ P ∈ t, P) ≠ 0) (Q : BinaryQuadraticForm ℤ) :
    binaryFormGenusChar t Q = 0 ↔ ¬ IsCoprime (Q.content : ℤ) (∏ P ∈ t, P) := by
  rw [binaryFormGenusChar_eq_zero_iff_not_exists, Q.exists_isCoprime_eval_iff hprod]

/-- For a finite set of prime discriminants, the total form character vanishes exactly when
the content and the product have a common nonunit factor. -/
@[simp] theorem binaryFormGenusChar_eq_zero_iff {t : Finset ℤ}
    (ht : ∀ P ∈ t, IsPrimeDiscriminant P) (Q : BinaryQuadraticForm ℤ) :
    binaryFormGenusChar t Q = 0 ↔ ¬ IsCoprime (Q.content : ℤ) (∏ P ∈ t, P) :=
  binaryFormGenusChar_eq_zero_iff_of_prod_ne_zero
    (prod_ne_zero_of_forall_isPrimeDiscriminant ht) Q

/-- The total form character is `1` on every principal form, since it represents `1` at
`(1, 0)`. -/
@[simp] theorem binaryFormGenusChar_principalForm (t : Finset ℤ) (D : ℤ) :
    binaryFormGenusChar t (principalForm D) = 1 := by
  rw [binaryFormGenusChar_eq_one_iff]
  exact ⟨1, 0, by simp [isCoprime_one_left]⟩

/-- The empty product gives the trivial character on all forms. -/
@[simp] theorem binaryFormGenusChar_empty (Q : BinaryQuadraticForm ℤ) :
    binaryFormGenusChar ∅ Q = 1 := by
  rw [binaryFormGenusChar_eq_one_iff]
  exact ⟨0, 0, by simp [isCoprime_one_right]⟩

/-- For a fundamental divisor, the total character agrees with the form character of the
bundled Dirichlet character. -/
theorem binaryFormGenusChar_eq_binaryQuadraticFormGenusChar {t : Finset ℤ}
    (ht : ∀ P ∈ t, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ t, ∀ P' ∈ t, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    {Q : BinaryQuadraticForm ℤ} {e : ℤ} (he : e % 4 = 0 ∨ e % 4 = 1)
    (hD : Q.discrim = (∏ P ∈ t, P) * e) :
    binaryFormGenusChar t Q = BinaryQuadraticForm.genusChar (genusChar t ht) Q := by
  classical
  have hχ : IsGenusChar Q.discrim (genusChar t ht) := hD ▸ isGenusChar_genusChar ht heven he
  by_cases hone : ∃ x y : ℤ, IsCoprime (Q.eval x y) (∏ P ∈ t, P) ∧
      genusCharFun t (Q.eval x y) = 1
  · obtain ⟨x, y, hcop, hval⟩ := hone
    rw [(binaryFormGenusChar_eq_one_iff t Q).2 ⟨x, y, hcop, hval⟩,
      hχ.genusChar_eq ((ZMod.isUnit_intCast_natAbs_iff_isCoprime _ _).2 hcop),
      genusChar_apply_int, hval]
  · by_cases hex : ∃ x y, IsCoprime (Q.eval x y) (∏ P ∈ t, P)
    · obtain ⟨x, y, hcop⟩ := hex
      rw [(binaryFormGenusChar_eq_neg_one_iff t Q).2 ⟨⟨x, y, hcop⟩, hone⟩,
        hχ.genusChar_eq ((ZMod.isUnit_intCast_natAbs_iff_isCoprime _ _).2 hcop),
        genusChar_apply_int]
      exact ((genusCharFun_eq_one_or_eq_neg_one ht hcop).resolve_left
        (fun h => hone ⟨x, y, hcop, h⟩)).symm
    · rw [(binaryFormGenusChar_eq_zero_iff_not_exists t Q).2 hex,
        genusChar_eq_zero (fun x y hu => hex ⟨x, y,
          (ZMod.isUnit_intCast_natAbs_iff_isCoprime _ _).1 hu⟩)]

/-- For a fundamental divisor of the form's discriminant, evaluate the form character at any
represented integer coprime to the product of the prime discriminants. -/
theorem binaryFormGenusChar_eq_of_represents {t : Finset ℤ}
    (ht : ∀ P ∈ t, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ t, ∀ P' ∈ t, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    {Q : BinaryQuadraticForm ℤ} {e : ℤ} (he : e % 4 = 0 ∨ e % 4 = 1)
    (hD : Q.discrim = (∏ P ∈ t, P) * e) {x y : ℤ}
    (hcop : IsCoprime (Q.eval x y) (∏ P ∈ t, P)) :
    binaryFormGenusChar t Q = genusCharFun t (Q.eval x y) := by
  have hχ : IsGenusChar Q.discrim (genusChar t ht) := hD ▸ isGenusChar_genusChar ht heven he
  rw [binaryFormGenusChar_eq_binaryQuadraticFormGenusChar ht heven he hD,
    hχ.genusChar_eq ((ZMod.isUnit_intCast_natAbs_iff_isCoprime _ _).2 hcop), genusChar_apply_int]

/-- Forms representing the same integers have the same total form character. -/
theorem binaryFormGenusChar_congr_of_exists_eval_iff (t : Finset ℤ)
    {Q Q' : BinaryQuadraticForm ℤ}
    (h : ∀ m : ℤ, (∃ x y, Q'.eval x y = m) ↔ ∃ x y, Q.eval x y = m) :
    binaryFormGenusChar t Q' = binaryFormGenusChar t Q := by
  classical
  have hp (p : ℤ → Prop) : (∃ x y, p (Q'.eval x y)) ↔ ∃ x y, p (Q.eval x y) := by
    constructor
    · rintro ⟨x, y, hxy⟩
      obtain ⟨u, v, huv⟩ := (h (Q'.eval x y)).1 ⟨x, y, rfl⟩
      exact ⟨u, v, huv ▸ hxy⟩
    · rintro ⟨x, y, hxy⟩
      obtain ⟨u, v, huv⟩ := (h (Q.eval x y)).2 ⟨x, y, rfl⟩
      exact ⟨u, v, huv ▸ hxy⟩
  rw [binaryFormGenusChar_def, binaryFormGenusChar_def]
  exact if_congr (hp (fun m => IsCoprime m (∏ P ∈ t, P) ∧ genusCharFun t m = 1)) rfl
    (if_congr (hp (fun m => IsCoprime m (∏ P ∈ t, P))) rfl rfl)

/-- Invertible substitutions preserve the total form character. -/
theorem binaryFormGenusChar_eq_of_eval_comp_equiv (t : Finset ℤ) {Q Q' : BinaryQuadraticForm ℤ}
    (g : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (h : ∀ v : ℤ × ℤ, Q'.eval v.1 v.2 = Q.eval (g v).1 (g v).2) :
    binaryFormGenusChar t Q' = binaryFormGenusChar t Q := by
  refine binaryFormGenusChar_congr_of_exists_eval_iff t fun m => ?_
  simpa only [Prod.exists] using g.exists_congr
    (p := fun v => Q'.eval v.1 v.2 = m) (q := fun v => Q.eval v.1 v.2 = m)
    (fun v => by rw [h v])

/-- The total form character is invariant under proper changes of variables. -/
@[simp] theorem binaryFormGenusChar_smul (t : Finset ℤ) (γ : SL(2, ℤ))
    (Q : BinaryQuadraticForm ℤ) : binaryFormGenusChar t (γ • Q) = binaryFormGenusChar t Q :=
  binaryFormGenusChar_congr_of_exists_eval_iff t (fun m => exists_eval_smul_iff γ Q (· = m))

/-- Changing the sign of the middle coefficient preserves the total form character. -/
@[simp] theorem binaryFormGenusChar_reflected (t : Finset ℤ) (Q : BinaryQuadraticForm ℤ) :
    binaryFormGenusChar t Q.reflected = binaryFormGenusChar t Q :=
  binaryFormGenusChar_eq_of_eval_comp_equiv t
    (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)) (fun v => Q.eval_reflected v.1 v.2)

/-- Scaling a form multiplies its character by the character of the scalar, when the product
of the prime discriminants is a fundamental divisor of the original discriminant. -/
theorem binaryFormGenusChar_smul' {t : Finset ℤ}
    (ht : ∀ P ∈ t, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ t, ∀ P' ∈ t, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    {Q : BinaryQuadraticForm ℤ} {e : ℤ} (he : e % 4 = 0 ∨ e % 4 = 1)
    (hD : Q.discrim = (∏ P ∈ t, P) * e) (μ : ℤ) :
    binaryFormGenusChar t (μ • Q) = genusCharFun t μ * binaryFormGenusChar t Q := by
  have hscaled :
      (∃ x y, IsCoprime ((μ • Q).eval x y) (∏ P ∈ t, P)) ↔
        IsCoprime μ (∏ P ∈ t, P) ∧ ∃ x y, IsCoprime (Q.eval x y) (∏ P ∈ t, P) := by
    simp only [eval_smul', IsCoprime.mul_left_iff]
    exact ⟨fun ⟨x, y, hμ, hxy⟩ => ⟨hμ, x, y, hxy⟩, fun ⟨hμ, x, y, hxy⟩ => ⟨x, y, hμ, hxy⟩⟩
  by_cases hc : IsCoprime μ (∏ P ∈ t, P) ∧ ∃ x y, IsCoprime (Q.eval x y) (∏ P ∈ t, P)
  · obtain ⟨hμ, x, y, hxy⟩ := hc
    have hD' : (μ • Q).discrim = (∏ P ∈ t, P) * (μ ^ 2 * e) := by
      rw [discrim_smul', hD, mul_left_comm]
    have hxy' : IsCoprime ((μ • Q).eval x y) (∏ P ∈ t, P) := by
      rw [eval_smul']
      exact hμ.mul_left hxy
    rw [binaryFormGenusChar_eq_of_represents ht heven
        (Int.sq_mul_emod_four_eq_zero_or_one he μ) hD' hxy',
      binaryFormGenusChar_eq_of_represents ht heven he hD hxy, eval_smul', genusCharFun_mul_right]
  · rw [(binaryFormGenusChar_eq_zero_iff_not_exists t (μ • Q)).2 (hc ∘ hscaled.mp)]
    rcases not_and_or.mp hc with hμ | hQ
    · rw [(genusCharFun_eq_zero_iff ht).2 hμ, zero_mul]
    · rw [(binaryFormGenusChar_eq_zero_iff_not_exists t Q).2 hQ, mul_zero]

/-- Negating a form multiplies its character by the sign of the fundamental divisor. -/
theorem binaryFormGenusChar_neg {t : Finset ℤ}
    (ht : ∀ P ∈ t, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ t, ∀ P' ∈ t, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    {Q : BinaryQuadraticForm ℤ} {e : ℤ} (he : e % 4 = 0 ∨ e % 4 = 1)
    (hD : Q.discrim = (∏ P ∈ t, P) * e) :
    binaryFormGenusChar t (-Q) = (∏ P ∈ t, P).sign * binaryFormGenusChar t Q := by
  simpa only [neg_one_smul, genusCharFun_neg_one_eq_sign_prod ht] using
    binaryFormGenusChar_smul' ht heven he hD (-1)

/-! ### The Kronecker character of a fundamental discriminant -/

/-- **The Kronecker character of a fundamental discriminant is a genus character.** For a
fundamental discriminant `d` and a cofactor `e ≡ 0, 1 (mod 4)`, the character `(d / ·)` modulo
`|d|` is `1` at every value prime to `d` of the principal form of discriminant `d * e`, so it takes
one value on the values prime to `d` of each form of discriminant `d * e`. The congruence on `e`
cannot be dropped: `x² + 2y²` has discriminant `(-4) * 2` and represents `1` and `3`, at which
`(-4 / ·)` takes the values `1` and `-1`. -/
theorem isGenusChar_fundamentalDiscriminantChar {d : ℤ} (hd : d.IsFundamentalDiscr) {e : ℤ}
    (he : e % 4 = 0 ∨ e % 4 = 1) : IsGenusChar (d * e) (fundamentalDiscriminantChar d hd) := by
  obtain ⟨s, hs, heven, rfl⟩ := hd.exists_finset_primeDiscriminant
  rw [fundamentalDiscriminantChar_eq_genusChar hd hs rfl, DirichletCharacter.changeLevel_self]
  exact isGenusChar_genusChar hs heven he

/-- **Evaluation law for the Kronecker form character.** Let `d` be a fundamental discriminant and
`Q` a form of discriminant `d * e` with `e ≡ 0, 1 (mod 4)`. The genus character of `(d / ·)` on `Q`
is the Kronecker symbol `(d / r)` at every represented integer `r = Q(x, y)` coprime to `d`, of
either sign. The form may be imprimitive, definite or indefinite, and of square or zero
discriminant. -/
theorem genusChar_fundamentalDiscriminantChar_eq_kroneckerSym {d : ℤ}
    (hd : d.IsFundamentalDiscr) {Q : BinaryQuadraticForm ℤ} {e : ℤ} (he : e % 4 = 0 ∨ e % 4 = 1)
    (hD : Q.discrim = d * e) {x y : ℤ} (hcop : IsCoprime (Q.eval x y) d) :
    BinaryQuadraticForm.genusChar (fundamentalDiscriminantChar d hd) Q =
      kroneckerSym d (Q.eval x y) := by
  have hχ : IsGenusChar Q.discrim (fundamentalDiscriminantChar d hd) :=
    hD ▸ isGenusChar_fundamentalDiscriminantChar hd he
  rw [hχ.genusChar_eq ((ZMod.isUnit_intCast_natAbs_iff_isCoprime _ _).2 hcop),
    fundamentalDiscriminantChar_intCast]

/-- **The total form character is the Kronecker form character.** Let `t` be a finite set of prime
discriminants whose product `δ` is a fundamental discriminant, so that at most one of them is even.
On each form `Q` of discriminant `δ * e` with `e ≡ 0, 1 (mod 4)`, the total character
`binaryFormGenusChar t Q` is the genus character of the Kronecker character `(δ / ·)`: both are
`0` when the content of `Q` is not coprime to `δ`, and otherwise both are `(δ / r)` at any
represented integer `r` coprime to `δ`. No sign, definiteness or nonsquare condition is imposed,
so this includes negative definite forms, imprimitive forms, and square and zero discriminants. -/
theorem binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar {t : Finset ℤ}
    (ht : ∀ P ∈ t, IsPrimeDiscriminant P) {δ : ℤ} (hδ : δ.IsFundamentalDiscr)
    (hprod : ∏ P ∈ t, P = δ) {Q : BinaryQuadraticForm ℤ} {e : ℤ} (he : e % 4 = 0 ∨ e % 4 = 1)
    (hD : Q.discrim = δ * e) :
    binaryFormGenusChar t Q =
      BinaryQuadraticForm.genusChar (fundamentalDiscriminantChar δ hδ) Q := by
  subst hprod
  rw [fundamentalDiscriminantChar_eq_genusChar hδ ht rfl, DirichletCharacter.changeLevel_self]
  exact binaryFormGenusChar_eq_binaryQuadraticFormGenusChar ht
    (fun _ hP _ hP' ↦ eq_of_isEvenPrimeDiscriminant_of_prod_eq hδ rfl hP hP') he hD

/-! ### Examples

Each example evaluates both characters on one form, at a represented integer coprime to `δ` or
through the content of the form. -/

private theorem isPrimeDiscriminant_neg_three : IsPrimeDiscriminant (-3) := by
  have h := isPrimeDiscriminant_oddPrimeDiscriminant (p := 3) Nat.prime_three (by decide)
  rwa [oddPrimeDiscriminant_of_mod_four_eq_three (by decide)] at h

private theorem isPrimeDiscriminant_five : IsPrimeDiscriminant 5 := by
  have h := isPrimeDiscriminant_oddPrimeDiscriminant (p := 5) Nat.prime_five (by decide)
  rwa [oddPrimeDiscriminant_of_mod_four_eq_one (by decide)] at h

/-- `(-4 / 3) = -1`. -/
private theorem kroneckerSym_neg_four_three : kroneckerSym (-4) 3 = -1 := by
  rw [← primeDiscriminantCharFun_eq_kroneckerSym isPrimeDiscriminant_neg_four,
    primeDiscriminantCharFun_neg_four]
  decide

-- At `Δ = -20 = (-4) * 5`, `x² + 5y²` represents `1` and `2x² + 2xy + 3y²` represents `3`.
example : binaryFormGenusChar {-4} ⟨1, 0, 5⟩ = 1 ∧ BinaryQuadraticForm.genusChar
    (fundamentalDiscriminantChar (-4) isPrimeDiscriminant_neg_four.isFundamentalDiscr)
      ⟨1, 0, 5⟩ = 1 := by
  rw [binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar (by simp)
      isPrimeDiscriminant_neg_four.isFundamentalDiscr (by simp) (e := 5) (by decide) (by decide),
    and_self, genusChar_fundamentalDiscriminantChar_eq_kroneckerSym _ (e := 5) (by decide)
      (by decide) (x := 1) (y := 0) (by rw [eval_one_zero]; exact isCoprime_one_left),
    eval_one_zero, kroneckerSym_one_right]

example : binaryFormGenusChar {-4} ⟨2, 2, 3⟩ = -1 ∧ BinaryQuadraticForm.genusChar
    (fundamentalDiscriminantChar (-4) isPrimeDiscriminant_neg_four.isFundamentalDiscr)
      ⟨2, 2, 3⟩ = -1 := by
  rw [binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar (by simp)
      isPrimeDiscriminant_neg_four.isFundamentalDiscr (by simp) (e := 5) (by decide) (by decide),
    and_self, genusChar_fundamentalDiscriminantChar_eq_kroneckerSym _ (e := 5) (by decide)
      (by decide) (x := 0) (y := 1)
      (by rw [eval_zero_one, Int.isCoprime_iff_gcd_eq_one]; decide),
    eval_zero_one, kroneckerSym_neg_four_three]

-- At `Δ = 12 = (-4) * (-3)`, `3x² - y²` represents `3`.
example : binaryFormGenusChar {-4} ⟨3, 0, -1⟩ = -1 ∧ BinaryQuadraticForm.genusChar
    (fundamentalDiscriminantChar (-4) isPrimeDiscriminant_neg_four.isFundamentalDiscr)
      ⟨3, 0, -1⟩ = -1 := by
  rw [binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar (by simp)
      isPrimeDiscriminant_neg_four.isFundamentalDiscr (by simp) (e := -3) (by decide)
      (by decide),
    and_self, genusChar_fundamentalDiscriminantChar_eq_kroneckerSym _ (e := -3) (by decide)
      (by decide) (x := 1) (y := 0)
      (by rw [eval_one_zero, Int.isCoprime_iff_gcd_eq_one]; decide),
    eval_one_zero, kroneckerSym_neg_four_three]

-- At `Δ = 48 = (-3) * (-16)`, `x² - 12y²` represents `1`, and the imprimitive form `2x² - 6y²`,
-- whose content `2` is coprime to `3`, represents `2`, where `(-3 / 2) = -1`.
example : binaryFormGenusChar {-3} ⟨1, 0, -12⟩ = 1 ∧ BinaryQuadraticForm.genusChar
    (fundamentalDiscriminantChar (-3) isPrimeDiscriminant_neg_three.isFundamentalDiscr)
      ⟨1, 0, -12⟩ = 1 := by
  rw [binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar
      (by simpa using isPrimeDiscriminant_neg_three)
      isPrimeDiscriminant_neg_three.isFundamentalDiscr (by simp) (e := -16) (by decide)
      (by decide),
    and_self, genusChar_fundamentalDiscriminantChar_eq_kroneckerSym _ (e := -16) (by decide)
      (by decide) (x := 1) (y := 0) (by rw [eval_one_zero]; exact isCoprime_one_left),
    eval_one_zero, kroneckerSym_one_right]

example : binaryFormGenusChar {-3} ⟨2, 0, -6⟩ = -1 ∧ BinaryQuadraticForm.genusChar
    (fundamentalDiscriminantChar (-3) isPrimeDiscriminant_neg_three.isFundamentalDiscr)
      ⟨2, 0, -6⟩ = -1 := by
  rw [binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar
      (by simpa using isPrimeDiscriminant_neg_three)
      isPrimeDiscriminant_neg_three.isFundamentalDiscr (by simp) (e := -16) (by decide)
      (by decide),
    and_self, genusChar_fundamentalDiscriminantChar_eq_kroneckerSym _ (e := -16) (by decide)
      (by decide) (x := 1) (y := 0)
      (by rw [eval_one_zero, Int.isCoprime_iff_gcd_eq_one]; decide),
    eval_one_zero, kroneckerSym_two_right]
  decide

-- At the square discriminant `Δ = 25 = 5 * 5`, `x² + xy - 6y²` represents `1`, `2x² + xy - 3y²`
-- represents `2`, where `(5 / 2) = -1`, and the content of `5x² + 5xy` is `5`.
example : binaryFormGenusChar {5} ⟨1, 1, -6⟩ = 1 ∧ BinaryQuadraticForm.genusChar
    (fundamentalDiscriminantChar 5 isPrimeDiscriminant_five.isFundamentalDiscr)
      ⟨1, 1, -6⟩ = 1 := by
  rw [binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar
      (by simpa using isPrimeDiscriminant_five)
      isPrimeDiscriminant_five.isFundamentalDiscr (by simp) (e := 5) (by decide) (by decide),
    and_self, genusChar_fundamentalDiscriminantChar_eq_kroneckerSym _ (e := 5) (by decide)
      (by decide) (x := 1) (y := 0) (by rw [eval_one_zero]; exact isCoprime_one_left),
    eval_one_zero, kroneckerSym_one_right]

example : binaryFormGenusChar {5} ⟨2, 1, -3⟩ = -1 ∧ BinaryQuadraticForm.genusChar
    (fundamentalDiscriminantChar 5 isPrimeDiscriminant_five.isFundamentalDiscr)
      ⟨2, 1, -3⟩ = -1 := by
  rw [binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar
      (by simpa using isPrimeDiscriminant_five)
      isPrimeDiscriminant_five.isFundamentalDiscr (by simp) (e := 5) (by decide) (by decide),
    and_self, genusChar_fundamentalDiscriminantChar_eq_kroneckerSym _ (e := 5) (by decide)
      (by decide) (x := 1) (y := 0)
      (by rw [eval_one_zero, Int.isCoprime_iff_gcd_eq_one]; decide),
    eval_one_zero, kroneckerSym_two_right]
  decide

example : binaryFormGenusChar {5} ⟨5, 5, 0⟩ = 0 ∧ BinaryQuadraticForm.genusChar
    (fundamentalDiscriminantChar 5 isPrimeDiscriminant_five.isFundamentalDiscr)
      ⟨5, 5, 0⟩ = 0 := by
  rw [binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar
      (by simpa using isPrimeDiscriminant_five)
      isPrimeDiscriminant_five.isFundamentalDiscr (by simp) (e := 5) (by decide) (by decide),
    and_self, genusChar_eq_zero_iff_not_isCoprime_content (by decide), content_def,
    Int.isCoprime_iff_gcd_eq_one]
  decide

-- At `Δ = 1` with no factors, the form `xy`, whose leading coefficient is `0`, represents `1` at
-- `(1, 1)`.
example : binaryFormGenusChar ∅ ⟨0, 1, 0⟩ = 1 ∧ BinaryQuadraticForm.genusChar
    (fundamentalDiscriminantChar 1 Int.isFundamentalDiscr_one) ⟨0, 1, 0⟩ = 1 := by
  rw [binaryFormGenusChar_eq_genusChar_fundamentalDiscriminantChar (by simp)
      Int.isFundamentalDiscr_one (by simp) (e := 1) (by decide) (by decide),
    and_self, genusChar_fundamentalDiscriminantChar_eq_kroneckerSym _ (e := 1) (by decide)
      (by decide) (x := 1) (y := 1) isCoprime_one_right, kroneckerSym_one_left]

-- The cofactor condition of `isGenusChar_fundamentalDiscriminantChar` cannot be dropped: at
-- `-8 = (-4) * 2`, the principal form `x² + 2y²` represents `3`, where `(-4 / 3) = -1`.
example : ¬ IsGenusChar ((-4) * 2)
    (fundamentalDiscriminantChar (-4) isPrimeDiscriminant_neg_four.isFundamentalDiscr) := by
  intro h
  have hval : (principalForm ((-4) * 2)).eval 1 1 = 3 := by
    rw [show (-4 : ℤ) * 2 = 4 * -2 by norm_num, principalForm_four_mul, eval_mk]
    norm_num
  have h3 := isGenusChar_iff.mp h 1 1 ((ZMod.isUnit_intCast_natAbs_iff_isCoprime _ _).2
    (by rw [hval, Int.isCoprime_iff_gcd_eq_one]; decide))
  rw [fundamentalDiscriminantChar_intCast, hval, kroneckerSym_neg_four_three] at h3
  exact absurd h3 (by decide)

end TauCeti.Multiquadratic
