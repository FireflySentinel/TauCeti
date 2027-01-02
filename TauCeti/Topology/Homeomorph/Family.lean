/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import TauCeti.Topology.Homeomorph.CompactOpen

/-!
# Inverses of continuous families of equivalences

For a family of equivalences from a compact space to a Hausdorff space, joint continuity of
forward evaluation implies joint continuity of inverse evaluation. This is the parametric form of
Mathlib's `Continuous.continuous_symm_of_equiv_compact_to_t2`; in particular it applies to
families of homeomorphisms. It allows inverse points to vary continuously without imposing a
topology on the type of equivalences itself. The proof uses Mathlib's compact-codomain
closed-graph criterion `continuous_of_isClosed_graph`.

The same holds without compactness of the space for families of permutations of a weakly locally
compact Hausdorff space that are all the identity outside one compact set `K`
(`TauCeti.continuous_equiv_symm_eval_of_isCompact`). Near a point `y₀`, take a compact
neighbourhood `C` of `y₀`: an inverse image of a point of `C` lies in `K` or is the point itself,
so the inverse evaluation maps `P × C` into the compact set `K ∪ C`, where the closed-graph
criterion applies again. This is the case of compactly supported diffeomorphisms of a noncompact
manifold.

For a family of homeomorphisms `h z : X ≃ₜ Y` with `X` locally compact and `Y` Hausdorff and
locally connected, neither compactness nor a common support is needed
(`TauCeti.continuous_homeomorph_symm_eval`), so a jointly continuous family is continuous into
`X ≃ₜ Y` (`TauCeti.continuous_homeomorph_of_continuous_uncurry`).
-/

public section

open Set Topology

namespace TauCeti

/-- Inverse evaluation is jointly continuous for a family of equivalences from a compact space
to a Hausdorff space whose forward evaluation is jointly continuous. The parameter space is
arbitrary. -/
theorem continuous_equiv_symm_eval {P X Y : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (e : P → X ≃ Y)
    (he : Continuous fun p : P × X ↦ e p.1 p.2) :
    Continuous fun p : P × Y ↦ (e p.1).symm p.2 := by
  refine continuous_of_isClosed_graph ?_
  have hgraph : Function.graph (fun p : P × Y ↦ (e p.1).symm p.2) =
      {q | e q.1.1 q.2 = q.1.2} := by
    ext ⟨⟨p, y⟩, x⟩
    exact (e p).symm_apply_eq.trans eq_comm
  rw [hgraph]
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- **Inverse evaluation of compactly supported permutations.** Let `e p` be a family of
permutations of a weakly locally compact Hausdorff space `X`, each equal to the identity outside
one compact set `K`. If forward evaluation is jointly continuous, so is inverse evaluation. The
parameter space is arbitrary. -/
theorem continuous_equiv_symm_eval_of_isCompact {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X] (e : P → X ≃ X) {K : Set X}
    (hK : IsCompact K) (hKe : ∀ p, ∀ x ∉ K, e p x = x)
    (he : Continuous fun p : P × X ↦ e p.1 p.2) :
    Continuous fun p : P × X ↦ (e p.1).symm p.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  obtain ⟨C, hC, hCq⟩ := exists_compact_mem_nhds q₀.2
  -- An inverse image of a point of `C` lies in `K` or is the point itself.
  have hmem (p : P) {y : X} (hy : y ∈ C) : (e p).symm y ∈ K ∪ C := by
    by_cases hx : (e p).symm y ∈ K
    · exact Or.inl hx
    · have hfix := hKe p _ hx
      rw [Equiv.apply_symm_apply] at hfix
      exact Or.inr (hfix ▸ hy)
  have : CompactSpace ↥(K ∪ C) := isCompact_iff_compactSpace.1 (hK.union hC)
  -- On `P × C` the inverse evaluation takes values in the compact set `K ∪ C`.
  let g : ↥((univ : Set P) ×ˢ C) → ↥(K ∪ C) := fun q ↦
    ⟨(e q.val.1).symm q.val.2, hmem _ q.property.2⟩
  have hg : Continuous g := by
    refine continuous_of_isClosed_graph ?_
    have hgraph : Function.graph g = {r | e r.1.val.1 r.2 = r.1.val.2} := by
      ext ⟨⟨⟨p, y⟩, hpy⟩, ⟨x, hx⟩⟩
      exact Subtype.ext_iff.trans ((e p).symm_apply_eq.trans eq_comm)
    have hcont : Continuous fun r : ↥((univ : Set P) ×ˢ C) × ↥(K ∪ C) ↦ e r.1.val.1 r.2 :=
      he.comp (f := fun r : ↥((univ : Set P) ×ˢ C) × ↥(K ∪ C) ↦ (r.1.val.1, r.2.val))
        (by fun_prop)
    rw [hgraph]
    exact isClosed_eq hcont (by fun_prop)
  have hon : ContinuousOn (fun p : P × X ↦ (e p.1).symm p.2) ((univ : Set P) ×ˢ C) :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_subtypeVal.comp hg)
  exact hon.continuousAt (prod_mem_nhds Filter.univ_mem hCq)

/-- **Inverse evaluation of a family of homeomorphisms.** Let `h z : X ≃ₜ Y` be a family with `X`
locally compact and `Y` Hausdorff and locally connected. If forward evaluation is jointly
continuous, so is inverse evaluation. The parameter space is arbitrary. -/
theorem continuous_homeomorph_symm_eval {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace X] [T2Space Y] [LocallyConnectedSpace Y]
    {h : Z → X ≃ₜ Y} (hh : Continuous fun w : Z × X => h w.1 w.2) :
    Continuous fun w : Z × Y => (h w.1).symm w.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨z₀, y₀⟩ => Filter.tendsto_def.2 fun U hU => ?_
  have : T2Space X := (h z₀).symm.t2Space
  set x₀ := (h z₀).symm y₀
  have hy₀ : h z₀ x₀ = y₀ := (h z₀).apply_symm_apply y₀
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
  have hx₀K : x₀ ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  -- separate `y₀` from the image of the part of `K` outside its interior
  have hfr : IsCompact (h z₀ '' (K \ interior K)) :=
    (hKc.diff isOpen_interior).image (h z₀).continuous
  have hdisj : Disjoint {y₀} (h z₀ '' (K \ interior K)) :=
    disjoint_singleton_left.2 fun ⟨x, hx, hxy⟩ =>
      hx.2 ((h z₀).injective (hxy.trans hy₀.symm) ▸ hx₀K)
  obtain ⟨A, B, hA, hB, hyA, hfrB, hAB⟩ :=
    SeparatedNhds.of_isCompact_isCompact isCompact_singleton hfr hdisj
  have hzB : ∀ᶠ z in 𝓝 z₀, ∀ x ∈ K \ interior K, h z x ∈ B :=
    (hKc.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx =>
      hh.continuousAt.eventually_mem (hB.mem_nhds (hfrB (mem_image_of_mem _ hx)))
  obtain ⟨W, hWsub, hWo, hyW, hWc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› y₀ (A ∩ h z₀ '' interior K)
      (Filter.inter_mem (hA.mem_nhds (hyA rfl))
        (((h z₀).isOpenMap _ isOpen_interior).mem_nhds ⟨x₀, hx₀K, hy₀⟩))
  have hzx : ∀ᶠ z in 𝓝 z₀, h z x₀ ∈ W :=
    (hh.comp (Continuous.prodMk_left x₀)).continuousAt.eventually_mem
      (hWo.mem_nhds (by simpa only [Function.comp_apply, hy₀] using hyW))
  filter_upwards [(hzB.and hzx).prod_nhds (hWo.mem_nhds hyW)] with ⟨z, y⟩ hw
  obtain ⟨⟨hz, hzW⟩, hy⟩ := hw
  -- the connected set `W` meets `h z '' interior K` and misses the image of the rest of `K`
  have hsub : W ⊆ h z '' interior K := by
    refine hWc.isPreconnected.subset_left_of_subset_union ((h z).isOpenMap _ isOpen_interior)
      (hKc.image (h z).continuous).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono interior_subset)) (fun v hv => ?_)
      ⟨h z x₀, hzW, mem_image_of_mem _ hx₀K⟩
    by_cases hvK : v ∈ h z '' K
    · obtain ⟨x, hx, rfl⟩ := hvK
      refine Or.inl (mem_image_of_mem _ (by_contra fun hxi => ?_))
      exact disjoint_left.1 hAB (hWsub hv).1 (hz x ⟨hx, hxi⟩)
    · exact Or.inr hvK
  obtain ⟨x, hx, hxy⟩ := hsub hy
  have hsymm : (h z).symm y = x := (h z).symm_apply_eq.mpr hxy.symm
  have hmem : (h z).symm y ∈ K := by
    rw [hsymm]
    exact interior_subset hx
  exact hKU hmem

/-- A jointly continuous family of homeomorphisms `h z : X ≃ₜ Y`, with `X` locally compact and
`Y` Hausdorff and locally connected, is continuous into the space of homeomorphisms. -/
theorem continuous_homeomorph_of_continuous_uncurry {Z X Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X] [T2Space Y]
    [LocallyConnectedSpace Y] {h : Z → X ≃ₜ Y} (hh : Continuous fun w : Z × X => h w.1 w.2) :
    Continuous h :=
  continuous_homeomorph_iff.2
    ⟨ContinuousMap.continuous_of_continuous_uncurry (fun z => (h z).toContinuousMap) hh,
      ContinuousMap.continuous_of_continuous_uncurry (fun z => (h z).symm.toContinuousMap)
        (continuous_homeomorph_symm_eval hh)⟩

end TauCeti
