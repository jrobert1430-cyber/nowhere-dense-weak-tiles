import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.MetricSpace.Basic

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace CompactWeakTile

/-- For a compact set `E` and locally finite measure `ν` on `Fin d → ℝ`,
    the convolution-density function `x ↦ ν ((fun t => x - t) ⁻¹' E)`
    is upper semicontinuous (in `ENNReal`). -/
theorem usc_measure_sub_preimage {d : ℕ} (E : Set (Fin d → ℝ)) (hE : IsCompact E)
    (ν : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν] :
    UpperSemicontinuous (fun x : Fin d → ℝ => ν ((fun t => x - t) ⁻¹' E)) := by
  intro x₀ c hc
  have hpre : ∀ x : Fin d → ℝ, (fun t => x - t) ⁻¹' E = (fun e => x - e) '' E := by
    intro x
    ext t
    simp only [mem_preimage, mem_image]
    constructor
    · intro ht
      exact ⟨x - t, ht, by abel⟩
    · rintro ⟨e, he, rfl⟩
      simpa using he
  let K₀ : Set (Fin d → ℝ) := (fun e => x₀ - e) '' E
  have hK₀_compact : IsCompact K₀ := hE.image (continuous_const.sub continuous_id)
  have hK₀_closed : IsClosed K₀ := hK₀_compact.isClosed
  let U : ℕ → Set (Fin d → ℝ) := fun n => Metric.thickening (1 / ((n : ℝ) + 1)) K₀
  have hU_anti : Antitone U := by
    intro m n hmn
    apply Metric.thickening_mono
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le hm hn
  have hU_meas : ∀ n, NullMeasurableSet (U n) ν := fun n =>
    (Metric.isOpen_thickening).measurableSet.nullMeasurableSet
  have hU_fin : ν (U 0) ≠ ⊤ := by
    have hbdd : Bornology.IsBounded (U 0) := hK₀_compact.isBounded.thickening
    exact hbdd.measure_lt_top.ne
  have hU_inter : (⋂ n, U n) = K₀ := by
    ext t
    simp only [mem_iInter, U, Metric.mem_thickening_iff]
    constructor
    · intro h
      choose y hyK hydist using h
      have htend_y : Tendsto y atTop (𝓝 t) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_comm]
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hn 1
        exact (hydist n).trans_le h1 |>.trans hN
      exact hK₀_closed.mem_of_tendsto htend_y (Eventually.of_forall hyK)
    · intro ht n
      exact ⟨t, ht, by simp only [dist_self]; positivity⟩
  have htend : Tendsto (fun n => ν (U n)) atTop (𝓝 (ν K₀)) := by
    rw [← hU_inter]
    exact MeasureTheory.tendsto_measure_iInter_atTop hU_meas hU_anti ⟨0, hU_fin⟩
  have hK₀_lt : ν K₀ < c := by
    change ν ((fun e => x₀ - e) '' E) < c
    rwa [← hpre x₀]
  have hev : ∀ᶠ n in atTop, ν (U n) < c := htend.eventually (gt_mem_nhds hK₀_lt)
  obtain ⟨N, hN⟩ := hev.exists
  filter_upwards [Metric.ball_mem_nhds x₀ (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] with x hx
  rw [hpre x]
  have hsub : (fun e => x - e) '' E ⊆ U N := by
    rintro _ ⟨e, he, rfl⟩
    change (x - e) ∈ Metric.thickening (1 / ((N : ℝ) + 1)) K₀
    rw [Metric.mem_thickening_iff]
    refine ⟨x₀ - e, ⟨e, he, rfl⟩, ?_⟩
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hx
  exact (measure_mono hsub).trans_lt hN

/-- **Theorem 1 (Compact Boundary-Null Weak-Tiling Theorem, all `d ≥ 1`):**
    If `E ⊂ ℝ^d` is compact and weakly tiles its complement `Eᶜ` with respect to
    a locally finite Borel measure `ν`, then `volume (frontier E) = 0`. -/
theorem compact_weakTile_measure_frontier_eq_zero
    {d : ℕ} (E : Set (Fin d → ℝ)) (hE : IsCompact E)
    (ν : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν]
    (hwt : ∀ᵐ x ∂volume, ν ((fun t => x - t) ⁻¹' E) = if x ∈ E then 0 else 1) :
    volume (frontier E) = 0 := by
  let f : (Fin d → ℝ) → ENNReal := fun x => ν ((fun t => x - t) ⁻¹' E)
  have hf_usc : UpperSemicontinuous f := usc_measure_sub_preimage E hE ν
  let S : Set (Fin d → ℝ) := {x | (1 : ENNReal) ≤ f x}
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff]
    have hcompl : Sᶜ = {x | f x < 1} := by
      ext x; simp [S]
    rw [hcompl]
    exact hf_usc.isOpen_preimage 1
  have hEc_open : IsOpen Eᶜ := hE.isClosed.isOpen_compl
  have hdiff_open : IsOpen (Eᶜ \ S) := hEc_open.sdiff hS_closed
  have hdiff_null : volume (Eᶜ \ S) = 0 := by
    have hsub : Eᶜ \ S ⊆ {x | ¬ (f x = if x ∈ E then 0 else 1)} := by
      rintro x ⟨hxE, hxS⟩ heq
      simp only [mem_compl_iff] at hxE
      simp only [S, mem_ofPred_eq, not_le] at hxS
      rw [if_neg hxE] at heq
      rw [heq] at hxS
      exact lt_irrefl 1 hxS
    exact measure_mono_null hsub (ae_iff.mp hwt)
  have hdiff_empty : Eᶜ \ S = ∅ := (hdiff_open.measure_eq_zero_iff volume).mp hdiff_null
  have hEc_sub_S : Eᶜ ⊆ S := Set.sdiff_eq_empty.mp hdiff_empty
  have hclEc_sub_S : closure Eᶜ ⊆ S := hS_closed.closure_subset_iff.mpr hEc_sub_S
  have hfr_sub_E : frontier E ⊆ E := by
    rw [frontier, hE.isClosed.closure_eq]
    exact sdiff_subset
  have hfr_sub_S : frontier E ⊆ S := by
    intro x hx
    apply hclEc_sub_S
    rw [frontier_eq_closure_inter_closure] at hx
    exact hx.2
  have hfr_bad : frontier E ⊆ {x | ¬ (f x = if x ∈ E then 0 else 1)} := by
    intro x hx heq
    have hxE : x ∈ E := hfr_sub_E hx
    have hxS : (1 : ENNReal) ≤ f x := hfr_sub_S hx
    rw [if_pos hxE] at heq
    rw [heq] at hxS
    exact not_le.mpr (zero_lt_one : (0 : ENNReal) < 1) hxS
  exact measure_mono_null hfr_bad (ae_iff.mp hwt)

/-- **Corollary 1:** No compact nowhere dense set `E ⊂ ℝ^d` of positive measure
    (in any dimension `d`) can weakly tile its complement by translations. -/
theorem not_weakTile_of_isCompact_isNowhereDense
    {d : ℕ} (E : Set (Fin d → ℝ)) (hE : IsCompact E)
    (hnd : IsNowhereDense E) (hpos : 0 < volume E)
    (ν : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν] :
    ¬ (∀ᵐ x ∂volume, ν ((fun t => x - t) ⁻¹' E) = if x ∈ E then 0 else 1) := by
  intro hwt
  have hfr0 := compact_weakTile_measure_frontier_eq_zero E hE ν hwt
  have hfr_eq : frontier E = E := by
    rw [frontier, hE.isClosed.closure_eq]
    have hint : interior E = ∅ := by
      have := hnd
      rw [IsNowhereDense, hE.isClosed.closure_eq] at this
      exact this
    rw [hint, sdiff_empty]
  rw [hfr_eq] at hfr0
  exact hpos.ne' hfr0

/-- **Lemma (Everywhere Lower Bound on Closure):**
    For any bounded, nowhere dense set `Ω ⊂ ℝ^d` that weakly tiles its complement
    with respect to a locally finite Borel measure `ν`, the closure `C = closure Ω`
    satisfies `1 ≤ ν ((fun t => x - t) ⁻¹' C)` for **every** `x ∈ ℝ^d`. -/
theorem one_le_closure_conv_of_nowhereDense_weakTile
    {d : ℕ} (Ω : Set (Fin d → ℝ)) (hb : Bornology.IsBounded Ω)
    (hnd : IsNowhereDense Ω)
    (ν : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν]
    (hwt : ∀ᵐ x ∂volume, ν ((fun t => x - t) ⁻¹' Ω) = if x ∈ Ω then 0 else 1) :
    ∀ x : Fin d → ℝ, (1 : ENNReal) ≤ ν ((fun t => x - t) ⁻¹' closure Ω) := by
  let C : Set (Fin d → ℝ) := closure Ω
  have hC_compact : IsCompact C := hb.isCompact_closure
  let fC : (Fin d → ℝ) → ENNReal := fun x => ν ((fun t => x - t) ⁻¹' C)
  have hfC_usc : UpperSemicontinuous fC := usc_measure_sub_preimage C hC_compact ν
  let S : Set (Fin d → ℝ) := {x | (1 : ENNReal) ≤ fC x}
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff]
    have hcompl : Sᶜ = {x | fC x < 1} := by ext x; simp [S]
    rw [hcompl]
    exact hfC_usc.isOpen_preimage 1
  have hCc_open : IsOpen Cᶜ := isClosed_closure.isOpen_compl
  have hdiff_open : IsOpen (Cᶜ \ S) := hCc_open.sdiff hS_closed
  have hdiff_null : volume (Cᶜ \ S) = 0 := by
    have hsub : Cᶜ \ S ⊆ {x | ¬ (ν ((fun t => x - t) ⁻¹' Ω) = if x ∈ Ω then 0 else 1)} := by
      rintro x ⟨hxC, hxS⟩ heq
      have hxΩ : x ∉ Ω := fun h => hxC (subset_closure h)
      rw [if_neg hxΩ] at heq
      have hmono : (1 : ENNReal) ≤ fC x := by
        rw [← heq]
        exact measure_mono (preimage_mono subset_closure)
      exact hxS hmono
    exact measure_mono_null hsub (ae_iff.mp hwt)
  have hdiff_empty : Cᶜ \ S = ∅ := (hdiff_open.measure_eq_zero_iff volume).mp hdiff_null
  have hCc_sub_S : Cᶜ ⊆ S := Set.sdiff_eq_empty.mp hdiff_empty
  have hclCc_sub_S : closure Cᶜ ⊆ S := hS_closed.closure_subset_iff.mpr hCc_sub_S
  have hclCc_univ : closure Cᶜ = Set.univ := by
    rw [closure_compl, (hnd : interior C = ∅), compl_empty]
  intro x
  have : x ∈ S := hclCc_sub_S (by rw [hclCc_univ]; trivial)
  exact this

/-- **Theorem 2 (Half-Density Obstruction for Arbitrary Bounded Measurable Nowhere Dense
    Sets with Symmetric Weak-Tiling Measure, all `d ≥ 1`):**
    If `Ω ⊂ ℝ^d` is bounded, measurable, nowhere dense, and weakly tiles `Ωᶜ` with respect to
    a symmetric locally finite Borel measure `ν` (which includes every spectral set by
    Lev–Matolcsi [LM22], where `ν` is the even autocorrelation-dual measure), then
    `volume Ω ≤ volume (closure Ω \ Ω)`, hence `2 * volume Ω ≤ volume (closure Ω)`. -/
theorem half_density_of_nowhereDense_symmetric_weakTile
    {d : ℕ} (Ω : Set (Fin d → ℝ)) (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) (hnd : IsNowhereDense Ω)
    (ν : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν] [SigmaFinite ν]
    (hsym : ν.map Neg.neg = ν)
    (hwt : ∀ᵐ x ∂volume, ν ((fun t => x - t) ⁻¹' Ω) = if x ∈ Ω then 0 else 1) :
    volume Ω ≤ volume (closure Ω \ Ω) := by
  let C : Set (Fin d → ℝ) := closure Ω
  let D : Set (Fin d → ℝ) := C \ Ω
  have hD_meas : MeasurableSet D := isClosed_closure.measurableSet.diff hm
  have hC_ge : ∀ x, (1 : ENNReal) ≤ ν ((fun t => x - t) ⁻¹' C) :=
    one_le_closure_conv_of_nowhereDense_weakTile Ω hb hnd ν hwt
  have hD_ge_on_Ω : ∀ᵐ x ∂volume, x ∈ Ω → (1 : ENNReal) ≤ ν ((fun t => x - t) ⁻¹' D) := by
    filter_upwards [hwt] with x hx hxΩ
    rw [if_pos hxΩ] at hx
    have hsplit : (fun t => x - t) ⁻¹' C =
        ((fun t => x - t) ⁻¹' Ω) ∪ ((fun t => x - t) ⁻¹' D) := by
      ext t
      simp only [mem_preimage, mem_union, D, Set.mem_sdiff]
      exact ⟨fun h => by by_cases hΩ : x - t ∈ Ω <;> [exact Or.inl hΩ; exact Or.inr ⟨h, hΩ⟩],
        fun h => h.elim (fun hΩ => subset_closure hΩ) (fun hD => hD.1)⟩
    have h1 := hC_ge x
    rw [hsplit] at h1
    calc (1 : ENNReal) ≤ ν (((fun t => x - t) ⁻¹' Ω) ∪ ((fun t => x - t) ⁻¹' D)) := h1
      _ ≤ ν ((fun t => x - t) ⁻¹' Ω) + ν ((fun t => x - t) ⁻¹' D) := measure_union_le _ _
      _ = 0 + ν ((fun t => x - t) ⁻¹' D) := by rw [hx]
      _ = ν ((fun t => x - t) ⁻¹' D) := zero_add _
  have hstep1 : volume Ω ≤ ∫⁻ x in Ω, ν ((fun t => x - t) ⁻¹' D) ∂volume := by
    calc volume Ω = ∫⁻ _ in Ω, (1 : ENNReal) ∂volume := by simp
      _ ≤ ∫⁻ x in Ω, ν ((fun t => x - t) ⁻¹' D) ∂volume := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' hm]
        filter_upwards [hD_ge_on_Ω] with x hx hxΩ
        exact hx hxΩ
  have hmeas_ind : ∀ (A B : Set (Fin d → ℝ)), MeasurableSet A → MeasurableSet B →
      Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        A.indicator (fun _ => (1 : ENNReal)) p.1 *
        B.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2)) := by
    intro A B hA hB
    have h1 : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        A.indicator (fun _ => (1 : ENNReal)) p.1) :=
      (measurable_const.indicator hA).comp measurable_fst
    have h2 : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        B.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2)) :=
      (measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd)
    exact h1.mul h2
  have hconv_eq : ∀ (A B : Set (Fin d → ℝ)), MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, ν ((fun t => x - t) ⁻¹' B) ∂volume =
      ∫⁻ t, volume (A ∩ ((fun x => x - t) ⁻¹' B)) ∂ν := by
    intro A B hA hB
    have h1 : ∫⁻ x in A, ν ((fun t => x - t) ⁻¹' B) ∂volume =
        ∫⁻ x, ∫⁻ t, A.indicator (fun _ => (1 : ENNReal)) x *
          B.indicator (fun _ => (1 : ENNReal)) (x - t) ∂ν ∂volume := by
      rw [← lintegral_indicator hA]
      congr 1; ext x
      by_cases hx : x ∈ A
      · simp only [indicator_of_mem hx, one_mul]
        have hpreB : MeasurableSet ((fun t => x - t) ⁻¹' B) :=
          (measurable_const.sub measurable_id) hB
        rw [← lintegral_indicator_one hpreB]
        rfl
      · simp [indicator_of_notMem hx]
    rw [h1, lintegral_lintegral_swap (hmeas_ind A B hA hB).aemeasurable]
    congr 1; ext t
    have hpreB : MeasurableSet ((fun x => x - t) ⁻¹' B) :=
      (measurable_id.sub measurable_const) hB
    rw [← lintegral_indicator_one (hA.inter hpreB)]
    congr 1; ext x
    by_cases hxA : x ∈ A <;> by_cases hxB : x - t ∈ B <;> simp [hxA, hxB]
  have hstep2 : ∫⁻ x in Ω, ν ((fun t => x - t) ⁻¹' D) ∂volume =
      ∫⁻ y in D, ν ((fun s => y - s) ⁻¹' Ω) ∂volume := by
    rw [hconv_eq Ω D hm hD_meas, hconv_eq D Ω hD_meas hm]
    conv_rhs => rw [← hsym]
    rw [lintegral_map (by
      have hm_prod := hmeas_ind D Ω hD_meas hm
      have hfn : (fun s : Fin d → ℝ => volume (D ∩ (fun y => y - s) ⁻¹' Ω)) =
          fun s => ∫⁻ y, D.indicator (fun _ => (1 : ENNReal)) y *
            Ω.indicator (fun _ => (1 : ENNReal)) (y - s) ∂volume := by
        ext s
        have hpreΩ : MeasurableSet ((fun y => y - s) ⁻¹' Ω) :=
          (measurable_id.sub measurable_const) hm
        rw [← lintegral_indicator_one (hD_meas.inter hpreΩ)]
        congr 1; ext y
        by_cases hyD : y ∈ D <;> by_cases hyΩ : y - s ∈ Ω <;> simp [hyD, hyΩ]
      rw [hfn]
      exact Measurable.lintegral_prod_left hm_prod) measurable_neg]
    congr 1; ext t
    have htrans : (fun y : Fin d → ℝ => y + t) ⁻¹' (Ω ∩ (fun x => x - t) ⁻¹' D) =
        D ∩ (fun y => y - (-t)) ⁻¹' Ω := by
      ext y
      simp only [mem_preimage, mem_inter_iff, add_sub_cancel_right, sub_neg_eq_add]
      exact and_comm
    rw [← htrans, measure_preimage_add_right]
  have hstep3 : ∫⁻ y in D, ν ((fun s => y - s) ⁻¹' Ω) ∂volume = volume D := by
    have hae : ∀ᵐ y ∂(volume.restrict D), ν ((fun s => y - s) ⁻¹' Ω) = 1 := by
      rw [ae_restrict_iff' hD_meas]
      filter_upwards [hwt] with y hy hyD
      have hyΩ : y ∉ Ω := hyD.2
      rw [if_neg hyΩ] at hy
      exact hy
    rw [lintegral_congr_ae hae]
    simp
  calc volume Ω ≤ ∫⁻ x in Ω, ν ((fun t => x - t) ⁻¹' D) ∂volume := hstep1
    _ = ∫⁻ y in D, ν ((fun s => y - s) ⁻¹' Ω) ∂volume := hstep2
    _ = volume D := hstep3

private lemma ennreal_sum_add_tsum_nat_add (f : ℕ → ENNReal) (N : ℕ) :
    (∑ n ∈ Finset.range N, f n) + (∑' k, f (N + k)) = ∑' n, f n := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_nat (f := fun k => f (N + k)), ENNReal.add_iSup]
    refine iSup_le (fun m => ?_)
    have hshift : (∑ n ∈ Finset.range N, f n) + ∑ k ∈ Finset.range m, f (N + k) =
        ∑ n ∈ Finset.range (N + m), f n := (Finset.sum_range_add f N m).symm
    rw [hshift]
    exact ENNReal.sum_le_tsum (Finset.range (N + m))
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le (fun m => ?_)
    calc ∑ n ∈ Finset.range m, f n
        ≤ ∑ n ∈ Finset.range (N + m), f n :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left m N))
      _ = (∑ n ∈ Finset.range N, f n) + ∑ k ∈ Finset.range m, f (N + k) :=
          Finset.sum_range_add f N m
      _ ≤ (∑ n ∈ Finset.range N, f n) + ∑' k, f (N + k) :=
          add_le_add le_rfl (ENNReal.sum_le_tsum (Finset.range m))

/-- **Theorem 3A (Continuous-Part Everywhere Lower Bound — ALL bounded measurable
    nowhere dense sets `Ω`, compact OR non-compact, all `d ≥ 1`):**
    If `Ω ⊂ ℝ^d` is bounded and nowhere dense, and `ν = ν_d + ν_c` weakly tiles `Ωᶜ`,
    where `ν_d = ∑' n, c n • dirac (t n)` is an arbitrary locally finite purely atomic
    measure (atoms may accumulate or even be dense!) and `ν_c` is locally finite, then
    `1 ≤ ν_c ((fun t => x - t) ⁻¹' closure Ω)` for **every** `x ∈ ℝ^d`. -/
theorem one_le_cont_closure_conv_of_nowhereDense_weakTile
    {d : ℕ} (Ω : Set (Fin d → ℝ)) (hb : Bornology.IsBounded Ω)
    (hnd : IsNowhereDense Ω)
    (c : ℕ → ENNReal) (t : ℕ → Fin d → ℝ)
    (ν_c : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν_c]
    (hν_d_lf : IsLocallyFiniteMeasure (Measure.sum (fun n => c n • Measure.dirac (t n))))
    (hwt : ∀ᵐ x ∂volume,
      (Measure.sum (fun n => c n • Measure.dirac (t n)) + ν_c) ((fun y => x - y) ⁻¹' Ω) =
      if x ∈ Ω then 0 else 1) :
    ∀ x : Fin d → ℝ, (1 : ENNReal) ≤ ν_c ((fun y => x - y) ⁻¹' closure Ω) := by
  let ν_d : Measure (Fin d → ℝ) := Measure.sum (fun n => c n • Measure.dirac (t n))
  let C : Set (Fin d → ℝ) := closure Ω
  have hC_compact : IsCompact C := hb.isCompact_closure
  have hfC_usc : UpperSemicontinuous (fun x : Fin d → ℝ => ν_c ((fun y => x - y) ⁻¹' C)) :=
    usc_measure_sub_preimage C hC_compact ν_c
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Fin d → ℝ)
  let R' : ℝ := max R 1
  have hΩ_sub : Ω ⊆ closedBall (0 : Fin d → ℝ) R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 1))
  -- Fix any x₀ ∈ ℝ^d and any ε ∈ (0, 1); we show 1 - ε ≤ ν_c (x₀ - C)
  intro x₀
  suffices hε : ∀ ε : ENNReal, 0 < ε → ε < 1 → 1 - ε ≤ ν_c ((fun y => x₀ - y) ⁻¹' C) by
    by_contra hlt
    push Not at hlt
    let a := ν_c ((fun y => x₀ - y) ⁻¹' C)
    let gap := (1 : ENNReal) - a
    have hgap_pos : 0 < gap := tsub_pos_of_lt hlt
    have hgap_le : gap ≤ 1 := tsub_le_self
    have hhalf_pos : 0 < gap / 2 := ENNReal.div_pos hgap_pos.ne' (by norm_num)
    have hhalf_lt : gap / 2 < gap :=
      ENNReal.half_lt_self hgap_pos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hgap_le)
    have hhalf_lt1 : gap / 2 < 1 := hhalf_lt.trans_le hgap_le
    have hbound : 1 - gap / 2 ≤ a := hε (gap / 2) hhalf_pos hhalf_lt1
    have h1 : 1 ≤ a + gap / 2 := by
      calc (1 : ENNReal) = (1 - gap / 2) + gap / 2 := (tsub_add_cancel_of_le hhalf_lt1.le).symm
        _ ≤ a + gap / 2 := add_le_add hbound le_rfl
    have h2 : a + gap / 2 < 1 := by
      have ha_add : a + gap = 1 := add_tsub_cancel_of_le hlt.le
      rw [← ha_add]
      exact ENNReal.add_lt_add_left (ne_top_of_lt (hlt.trans_le le_top)) hhalf_lt
    exact not_lt.mpr h1 h2
  intro ε hε_pos hε_lt1
  let M : Set (Fin d → ℝ) := closedBall x₀ (1 + R')
  have hM_fin : ν_d M < ⊤ := (isBounded_closedBall).measure_lt_top
  have hM_meas : MeasurableSet M := isClosed_closedBall.measurableSet
  let g : ℕ → ENNReal := fun n => if t n ∈ M then c n else 0
  have hM_sum : ∑' n, g n = ν_d M := by
    simp only [g, ν_d, Measure.sum_apply _ hM_meas, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hM_meas]
    congr 1; ext n
    by_cases htm : t n ∈ M <;> simp [htm]
  have hsum_ne_top : (∑' n, g n) ≠ ⊤ := by
    rw [hM_sum]; exact hM_fin.ne
  -- Exists N such that the tail ∑' k, g (N + k) < ε
  have hN_exists : ∃ N : ℕ, (∑' k, g (N + k)) < ε := by
    have htend_part : Tendsto (fun N => ∑ n ∈ Finset.range N, g n) atTop (𝓝 (∑' n, g n)) :=
      ENNReal.summable.hasSum.tendsto_sum_nat
    by_cases htot0 : (∑' n, g n) = 0
    · refine ⟨0, ?_⟩
      simpa [htot0] using hε_pos
    · have hlt_tot : (∑' n, g n) - ε < ∑' n, g n := by
        exact ENNReal.sub_lt_self hsum_ne_top htot0 hε_pos.ne'
      obtain ⟨N, hN⟩ := (htend_part.eventually (lt_mem_nhds hlt_tot)).exists
      refine ⟨N, ?_⟩
      have hsplit : (∑ n ∈ Finset.range N, g n) + (∑' k, g (N + k)) = ∑' n, g n :=
        ennreal_sum_add_tsum_nat_add g N
      by_contra hge
      push Not at hge
      have h1 : (∑' n, g n) - ε + ε < (∑ n ∈ Finset.range N, g n) + ∑' k, g (N + k) :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_lt (hε_lt1.trans_le le_top)) hN hge
      rw [hsplit] at h1
      have h2 : (∑' n, g n) ≤ (∑' n, g n) - ε + ε := le_tsub_add
      exact not_lt.mpr h2 h1
  obtain ⟨N, hN⟩ := hN_exists
  let F : Set (Fin d → ℝ) := C ∪ ⋃ n ∈ Finset.range N, (fun z => z + t n) '' C
  have hF_closed : IsClosed F := by
    refine isClosed_closure.union ?_
    refine (Finset.finite_toSet _).isClosed_biUnion (fun n _ => ?_)
    exact (hC_compact.image (continuous_id.add continuous_const)).isClosed
  have hF_nd : IsNowhereDense F := by
    have hmeag : IsMeagre F := by
      refine (hnd.closure.isMeagre).union ?_
      refine isMeagre_biUnion (Finset.countable_toSet _) (fun n _ => ?_)
      have hnd_img : IsNowhereDense ((fun z => z + t n) '' C) :=
        (Homeomorph.addRight (t n)).isInducing.isNowhereDense_image hnd.closure
      exact hnd_img.isMeagre
    rw [IsNowhereDense, hF_closed.closure_eq]
    by_contra hne
    exact not_isMeagre_of_isOpen isOpen_interior (Set.nonempty_iff_ne_empty.mpr hne)
      (hmeag.mono interior_subset)
  let W : Set (Fin d → ℝ) := ball x₀ 1 \ F
  have hW_open : IsOpen W := isOpen_ball.sdiff hF_closed
  let S : Set (Fin d → ℝ) := {x | 1 - ε ≤ ν_c ((fun y => x - y) ⁻¹' C)}
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff]
    have hcompl : Sᶜ = {x | ν_c ((fun y => x - y) ⁻¹' C) < 1 - ε} := by
      ext x; simp only [S, mem_compl_iff, mem_ofPred_eq, not_le]
    rw [hcompl]
    exact hfC_usc.isOpen_preimage (1 - ε)
  have hWS_null : volume (W \ S) = 0 := by
    have hsub : W \ S ⊆ {x | ¬ ((ν_d + ν_c) ((fun y => x - y) ⁻¹' Ω) = if x ∈ Ω then 0 else 1)} := by
      rintro x ⟨⟨hxB, hxF⟩, hxS⟩ heq
      have hxC : x ∉ C := fun h => hxF (Or.inl h)
      have hxΩ : x ∉ Ω := fun h => hxC (subset_closure h)
      rw [if_neg hxΩ] at heq
      have hνd_le : ν_d ((fun y => x - y) ⁻¹' Ω) < ε := by
        have hsub_C : (fun y => x - y) ⁻¹' Ω ⊆ (fun y => x - y) ⁻¹' C :=
          preimage_mono subset_closure
        have hmeas_C : MeasurableSet ((fun y => x - y) ⁻¹' C) :=
          (continuous_const.sub continuous_id).measurable isClosed_closure.measurableSet
        have hterm0 : ∀ n < N, c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C) = 0 := by
          intro n hn
          rw [Measure.dirac_apply' _ hmeas_C]
          have hnotmem : t n ∉ (fun y => x - y) ⁻¹' C := by
            intro hmem
            apply hxF
            right
            simp only [mem_iUnion]
            exact ⟨n, Finset.mem_range.mpr hn, x - t n, hmem, by abel_nf⟩
          simp [indicator_of_notMem hnotmem]
        have hterm_le : ∀ k : ℕ, c (N + k) * Measure.dirac (t (N + k)) ((fun y => x - y) ⁻¹' C) ≤
            g (N + k) := by
          intro k
          rw [Measure.dirac_apply' _ hmeas_C]
          by_cases hmem : t (N + k) ∈ (fun y => x - y) ⁻¹' C
          · simp only [indicator_of_mem hmem]
            have htnM : t (N + k) ∈ M := by
              rw [mem_closedBall]
              have h1 : dist (x - t (N + k)) 0 ≤ R' := by
                have hC_sub : C ⊆ closedBall (0 : Fin d → ℝ) R' :=
                  closure_minimal hΩ_sub isClosed_closedBall
                exact mem_closedBall.mp (hC_sub hmem)
              have h2 : dist x x₀ < 1 := mem_ball.mp hxB
              calc dist (t (N + k)) x₀ ≤ dist (t (N + k)) x + dist x x₀ := dist_triangle _ _ _
                _ = dist (x - t (N + k)) 0 + dist x x₀ := by
                    simp [dist_eq_norm, norm_sub_rev]
                _ ≤ R' + 1 := by linarith
                _ = 1 + R' := add_comm _ _
            simp [g, htnM]
          · simp [indicator_of_notMem hmem]
        calc ν_d ((fun y => x - y) ⁻¹' Ω)
            ≤ ν_d ((fun y => x - y) ⁻¹' C) := measure_mono hsub_C
          _ = ∑' n, c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C) := by
              simp only [ν_d, Measure.sum_apply _ hmeas_C, Measure.smul_apply, smul_eq_mul]
          _ = (∑ n ∈ Finset.range N, c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C)) +
              (∑' k, c (N + k) * Measure.dirac (t (N + k)) ((fun y => x - y) ⁻¹' C)) :=
              (ennreal_sum_add_tsum_nat_add
                (fun n => c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C)) N).symm
          _ = ∑' k, c (N + k) * Measure.dirac (t (N + k)) ((fun y => x - y) ⁻¹' C) := by
              rw [Finset.sum_eq_zero (fun n hn => hterm0 n (Finset.mem_range.mp hn)), zero_add]
          _ ≤ ∑' k, g (N + k) := ENNReal.tsum_le_tsum hterm_le
          _ < ε := hN
      have hsum_eq : ν_d ((fun y => x - y) ⁻¹' Ω) + ν_c ((fun y => x - y) ⁻¹' Ω) = 1 := by
        simpa [Measure.add_apply] using heq
      have hνc_ge : 1 - ε ≤ ν_c ((fun y => x - y) ⁻¹' C) := by
        have h1 : 1 - ε ≤ ν_c ((fun y => x - y) ⁻¹' Ω) := by
          rw [tsub_le_iff_left]
          calc (1 : ENNReal) = ν_d ((fun y => x - y) ⁻¹' Ω) + ν_c ((fun y => x - y) ⁻¹' Ω) := hsum_eq.symm
            _ ≤ ε + ν_c ((fun y => x - y) ⁻¹' Ω) := add_le_add hνd_le.le le_rfl
        exact h1.trans (measure_mono (preimage_mono subset_closure))
      exact hxS hνc_ge
    exact measure_mono_null hsub (ae_iff.mp hwt)
  have hWS_empty : W \ S = ∅ := ((hW_open.sdiff hS_closed).measure_eq_zero_iff volume).mp hWS_null
  have hW_sub_S : W ⊆ S := Set.sdiff_eq_empty.mp hWS_empty
  -- Since F is closed and nowhere dense, W = ball x₀ 1 \ F is dense in ball x₀ 1, so x₀ ∈ closure W ⊆ S
  have hx₀_clW : x₀ ∈ closure W := by
    rw [Metric.mem_closure_iff]
    intro r hr
    let B' := ball x₀ (min r 1)
    have hB'_open : IsOpen B' := isOpen_ball
    have hB'_ne : B'.Nonempty := ⟨x₀, mem_ball_self (lt_min hr one_pos)⟩
    have hB'_not_sub : ¬ (B' ⊆ F) := by
      intro hsub
      have hne : (interior F).Nonempty := hB'_ne.mono (interior_maximal hsub hB'_open)
      have hint : interior F = ∅ := by
        have := hF_nd
        rw [IsNowhereDense, hF_closed.closure_eq] at this
        exact this
      rw [hint] at hne
      exact hne.ne_empty rfl
    obtain ⟨y, hyB', hyF⟩ := Set.not_subset.mp hB'_not_sub
    have hyr : dist x₀ y < r := by
      rw [dist_comm]
      exact (mem_ball.mp hyB').trans_le (min_le_left r 1)
    have hy1 : y ∈ ball x₀ 1 := by
      exact (mem_ball.mp hyB').trans_le (min_le_right r 1)
    exact ⟨y, ⟨hy1, hyF⟩, hyr⟩
  exact hS_closed.closure_subset_iff.mpr hW_sub_S hx₀_clW

/-- **Corollary 3B (No Purely-Atomic Weak Tiling of ANY Bounded Nowhere Dense Set, all `d ≥ 1`):**
    No bounded nowhere dense set `Ω ⊂ ℝ^d` (compact OR non-compact! even without assuming
    `0 < volume Ω`!) can weakly tile its complement with respect to ANY locally finite
    purely atomic measure `ν = ∑' n, c n • dirac (t n)` (even with accumulating or dense atoms). -/
theorem not_purelyAtomic_weakTile_of_isNowhereDense
    {d : ℕ} (Ω : Set (Fin d → ℝ)) (hb : Bornology.IsBounded Ω)
    (hnd : IsNowhereDense Ω)
    (c : ℕ → ENNReal) (t : ℕ → Fin d → ℝ)
    (hν_d_lf : IsLocallyFiniteMeasure (Measure.sum (fun n => c n • Measure.dirac (t n)))) :
    ¬ (∀ᵐ x ∂volume,
      (Measure.sum (fun n => c n • Measure.dirac (t n))) ((fun y => x - y) ⁻¹' Ω) =
      if x ∈ Ω then 0 else 1) := by
  intro hwt
  have hwt' : ∀ᵐ x ∂volume,
      (Measure.sum (fun n => c n • Measure.dirac (t n)) + (0 : Measure (Fin d → ℝ)))
        ((fun y => x - y) ⁻¹' Ω) = if x ∈ Ω then 0 else 1 := by
    simpa using hwt
  have hge := one_le_cont_closure_conv_of_nowhereDense_weakTile Ω hb hnd c t 0 hν_d_lf hwt' 0
  simp at hge


end CompactWeakTile
