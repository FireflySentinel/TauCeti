/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.MetricSpace.ImageCoverage
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Invariance of domain with parameters

Let `M` and `N` be manifolds without boundary charted on real normed spaces `E` and `F`, `F` finite
dimensional, with the same `finrank`, and let `B` be any topological space. If `O ⊆ B × M` is open,
`f : B × M → N` is continuous on `O` and `w ↦ (w.1, f w)` is injective on `O`, then this map is an
open embedding of `O` into `B × N`. No assumption is made on `B`, so this does not follow from
invariance of domain applied to `B × M`. The case of an infinite dimensional `E` is the case of rank
zero: then `F` is trivial and, in coordinates, the map is the first projection.

This is the openness statement used to show that a fibre-preserving injective germ between
trivial bundles is a homeomorphism onto an open set, as in Kister's theorem.

## Main results

* `IsOpen.image_fst_prodMk_of_continuousOn_of_injOn`: invariance of domain with parameters.
* `IsOpen.isOpenEmbedding_restrict_fst_prodMk_of_continuousOn_of_injOn`: the same as an open
  embedding.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Germ.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

public section

open Set Topology Filter Metric Module

variable {B E F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- The case of `IsOpen.image_fst_prodMk_of_continuousOn_of_injOn` for maps between normed
spaces. -/
private theorem isOpen_image_fst_prodMk_of_normed {O : Set (B × E)} (hO : IsOpen O)
    {f : B × E → F} (hf : ContinuousOn f O) (hinj : InjOn (fun w => (w.1, f w)) O)
    (hEF : finrank ℝ E = finrank ℝ F) : IsOpen ((fun w => (w.1, f w)) '' O) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- `E` is infinite dimensional, so `F` is trivial and the map is the first projection.
    have : Subsingleton F :=
      finrank_zero_iff.1 (hEF ▸ finrank_of_not_finite hE)
    have h : (fun w => (w.1, f w)) '' O = Prod.fst ⁻¹' (Prod.fst '' O) := by
      ext ⟨b, v⟩
      constructor
      · rintro ⟨w, hw, h⟩
        exact ⟨w, hw, (Prod.mk.inj h).1⟩
      · rintro ⟨w, hw, h⟩
        exact ⟨w, hw, Prod.ext h (Subsingleton.elim _ _)⟩
    rw [h]
    exact (isOpenMap_fst _ hO).preimage continuous_fst
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨b₀, y₀⟩, h₀, rfl⟩
  obtain ⟨U, T, hU, hT, hbU, hyT, hUT⟩ := isOpen_prod_iff.mp hO b₀ y₀ h₀
  obtain ⟨ε, hε, hεT⟩ := nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds hyT)
  have hsub : ∀ b ∈ U, ∀ y ∈ closedBall y₀ ε, (b, y) ∈ O := fun b hb y hy => hUT ⟨hb, hεT hy⟩
  have hcont : ∀ b ∈ U, ContinuousOn (fun y => f (b, y)) (closedBall y₀ ε) := fun b hb =>
    hf.comp (Continuous.prodMk_right b).continuousOn fun y hy => hsub b hb y hy
  have hinjb : ∀ b ∈ U, InjOn (fun y => f (b, y)) (closedBall y₀ ε) := fun b hb y hy z hz h =>
    congrArg Prod.snd (hinj (hsub b hb y hy) (hsub b hb z hz) (Prod.ext rfl h))
  have hopen : ∀ b ∈ U, IsOpen ((fun y => f (b, y)) '' ball y₀ ε) := fun b hb =>
    isOpen_ball.image_of_continuousOn_of_injOn ((hcont b hb).mono ball_subset_closedBall)
      ((hinjb b hb).mono ball_subset_closedBall) hEF
  obtain ⟨δ, hδ, hδy⟩ := nhds_basis_ball.mem_iff.mp
    ((hopen b₀ hbU).mem_nhds (mem_image_of_mem _ (mem_ball_self hε)))
  have hsep (y : E) (hy : y ∈ sphere y₀ ε) : δ ≤ dist (f (b₀, y)) (f (b₀, y₀)) :=
    le_of_not_gt fun h => by
      obtain ⟨z, hz, hzy⟩ := hδy (mem_ball.mpr h)
      have := hinjb b₀ hbU (ball_subset_closedBall hz) (sphere_subset_closedBall hy) hzy
      exact (mem_ball.mp (this ▸ hz)).ne (mem_sphere.mp hy)
  have htube : ∀ᶠ b in 𝓝 b₀, ∀ y ∈ closedBall y₀ ε, dist (f (b, y)) (f (b₀, y)) < δ / 2 := by
    rw [← hU.nhdsWithin_eq hbU]
    exact (isCompact_closedBall y₀ ε).eventually_forall_dist_lt_of_continuousOn
      (f := fun b y => f (b, y)) (hf.mono fun w hw => hsub w.1 hw.1 w.2 hw.2) hbU (half_pos hδ)
  obtain ⟨V, hV, hVo, hbV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hbU) htube)
  refine mem_of_superset (prod_mem_nhds (hVo.mem_nhds hbV)
    (ball_mem_nhds (f (b₀, y₀)) (half_pos hδ))) ?_
  rintro ⟨b, u⟩ ⟨hb, hu⟩
  have hbU' := (hV hb).1
  obtain ⟨y, hy, hyu⟩ := (hopen b hbU').ball_subset_image_of_dist_lt
    ((isCompact_closedBall y₀ ε).image_of_continuousOn (hcont b hbU')).isClosed hε hsep
    ((hV hb).2 y₀ (mem_closedBall_self hε.le))
    (fun y hy => ((hV hb).2 y (sphere_subset_closedBall hy)).le) hu
  exact ⟨(b, y), hsub b hbU' y (ball_subset_closedBall hy), Prod.ext rfl hyu⟩

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace F N]

omit [FiniteDimensional ℝ E] in
/-- **Invariance of domain with parameters.** Let `M` and `N` be manifolds without boundary charted
on real normed spaces `E` and `F` with `F` finite dimensional and the same `finrank`, `B` any
topological space, `O ⊆ B × M` open and `f : B × M → N` continuous on `O`. If `w ↦ (w.1, f w)` is
injective on `O`, then it maps `O` onto an open subset of `B × N`. -/
theorem IsOpen.image_fst_prodMk_of_continuousOn_of_injOn {O : Set (B × M)} (hO : IsOpen O)
    {f : B × M → N} (hf : ContinuousOn f O) (hinj : InjOn (fun w => (w.1, f w)) O)
    (hEF : finrank ℝ E = finrank ℝ F) : IsOpen ((fun w => (w.1, f w)) '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w₀, hw₀, rfl⟩
  -- read `f` in a chart at `w₀` and a chart at `f w₀`
  let e' := chartAt F (f w₀)
  let Φ := (OpenPartialHomeomorph.refl B).prod (chartAt E w₀.2)
  let Ψ := (OpenPartialHomeomorph.refl B).prod e'
  let g : B × E → F := fun z => e' (f (Φ.symm z))
  let U : Set (B × E) := Φ.target ∩ Φ.symm ⁻¹' (O ∩ f ⁻¹' e'.source)
  have hU : IsOpen U := Φ.isOpen_inter_preimage_symm (hf.isOpen_inter_preimage hO e'.open_source)
  have hg : ContinuousOn g U :=
    e'.continuousOn.comp (hf.comp (Φ.continuousOn_symm.mono inter_subset_left) fun _ hz => hz.2.1)
      fun _ hz => hz.2.2
  have hgi : InjOn (fun z => (z.1, g z)) U := fun z hz v hv h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine Φ.symm.injOn hz.1 hv.1 (hinj hz.2.1 hv.2.1 (Prod.ext h₁ ?_))
    exact e'.injOn hz.2.2 hv.2.2 h₂
  have himg : IsOpen (Ψ.symm '' ((fun z => (z.1, g z)) '' U)) :=
    Ψ.symm.isOpen_image_of_subset_source (isOpen_image_fst_prodMk_of_normed hU hg hgi hEF) <| by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨mem_univ _, e'.map_source hz.2.2⟩
  have hw : w₀ ∈ Φ.source := ⟨mem_univ _, mem_chart_source E w₀.2⟩
  refine mem_of_superset (himg.mem_nhds ?_) ?_
  · have hΦ : Φ w₀ ∈ U := by
      refine ⟨Φ.map_source hw, ?_⟩
      rw [mem_preimage, Φ.left_inv hw]
      exact ⟨hw₀, mem_chart_source F (f w₀)⟩
    refine ⟨_, ⟨Φ w₀, hΦ, rfl⟩, ?_⟩
    have h : g (Φ w₀) = e' (f w₀) :=
      congrArg (fun w => e' (f w)) (Φ.left_inv hw)
    -- `Ψ.symm` acts by `e'.symm` on the second coordinate
    exact Prod.ext rfl ((congrArg e'.symm h).trans (e'.left_inv (mem_chart_source F (f w₀))))
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨Φ.symm z, hz.2.1, Prod.ext rfl (e'.left_inv hz.2.2).symm⟩

omit [FiniteDimensional ℝ E] in
/-- Under the hypotheses of invariance of domain with parameters, `w ↦ (w.1, f w)` restricted to `O`
is an open embedding. -/
theorem IsOpen.isOpenEmbedding_restrict_fst_prodMk_of_continuousOn_of_injOn {O : Set (B × M)}
    (hO : IsOpen O) {f : B × M → N} (hf : ContinuousOn f O)
    (hinj : InjOn (fun w => (w.1, f w)) O) (hEF : finrank ℝ E = finrank ℝ F) :
    IsOpenEmbedding (O.domRestrict fun w => (w.1, f w)) := by
  refine .of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_fst.prodMk hf))
    (injOn_iff_injective.mp hinj) fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  rw [image_domRestrict]
  exact (hV.inter hO).image_fst_prodMk_of_continuousOn_of_injOn (E := E) (F := F)
    (hf.mono inter_subset_right) (hinj.mono inter_subset_right) hEF
