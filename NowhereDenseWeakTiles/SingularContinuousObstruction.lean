import NowhereDenseWeakTiles.CompactWeakTile
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.Compact

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal

namespace CompactWeakTile

/-! ### Essential Closure (`Ω*`) and Tonelli Null-Set Invariance -/

/-- The essential closure (Lebesgue measure-theoretic support) of `Ω ⊂ ℝ^d`:
    points every open ball around which meets `Ω` in positive Lebesgue measure. -/
def essClosure {d : ℕ} (Ω : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∀ r : ℝ, 0 < r → 0 < volume (Ω ∩ Metric.ball x r)}

theorem essClosure_subset_closure {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    essClosure Ω ⊆ closure Ω := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro r hr
  have hpos := hx r hr
  have hne : (Ω ∩ Metric.ball x r).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨y, hyΩ, hyB⟩ := hne
  exact ⟨y, hyΩ, by simpa [dist_comm] using mem_ball.mp hyB⟩

theorem isClosed_essClosure {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    IsClosed (essClosure Ω) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx r hr
  rw [Metric.mem_closure_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx (r / 2) (half_pos hr)
  have hsub : Ω ∩ Metric.ball y (r / 2) ⊆ Ω ∩ Metric.ball x r := by
    rintro z ⟨hzΩ, hzB⟩
    refine ⟨hzΩ, mem_ball.mpr ?_⟩
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < r / 2 + r / 2 := add_lt_add (mem_ball.mp hzB) (by simpa [dist_comm] using hxy)
      _ = r := add_halves r
  exact (hy (r / 2) (half_pos hr)).trans_le (measure_mono hsub)

theorem isCompact_essClosure {d : ℕ} (Ω : Set (Fin d → ℝ)) (hb : Bornology.IsBounded Ω) :
    IsCompact (essClosure Ω) :=
  hb.isCompact_closure.of_isClosed_subset (isClosed_essClosure Ω) (essClosure_subset_closure Ω)

theorem volume_diff_essClosure_eq_zero {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    volume (Ω \ essClosure Ω) = 0 := by
  obtain ⟨B, hB_cnt, _, hB_basis⟩ :=
    TopologicalSpace.exists_countable_basis (Fin d → ℝ)
  let B₀ : Set (Set (Fin d → ℝ)) := {U ∈ B | volume (Ω ∩ U) = 0}
  have hB₀_cnt : B₀.Countable := hB_cnt.mono (fun _ h => h.1)
  have hsub : Ω \ essClosure Ω ⊆ ⋃ U ∈ B₀, Ω ∩ U := by
    rintro x ⟨hxΩ, hxnot⟩
    simp only [essClosure, mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hxnot
    obtain ⟨r, hr, hzero⟩ := hxnot
    obtain ⟨U, hUB, hxU, hUsub⟩ := hB_basis.mem_nhds_iff.mp (Metric.ball_mem_nhds x hr)
    have hUzero : volume (Ω ∩ U) = 0 :=
      measure_mono_null (inter_subset_inter_right Ω hUsub) hzero
    exact mem_biUnion (show U ∈ B₀ from ⟨hUB, hUzero⟩) ⟨hxΩ, hxU⟩
  refine measure_mono_null hsub ?_
  exact measure_biUnion_null_iff hB₀_cnt |>.mpr (fun U hU => hU.2)

theorem nonempty_essClosure_of_pos_volume {d : ℕ} (Ω : Set (Fin d → ℝ))
    (hpos : 0 < volume Ω) : (essClosure Ω).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have h0 := volume_diff_essClosure_eq_zero Ω
  rw [hempty, sdiff_empty] at h0
  exact hpos.ne' h0

/-- Tonelli null-set invariance: for any σ-finite Borel measure `ν` and measurable Lebesgue-null
    set `N ⊂ ℝ^d`, `ν (x - N) = 0` for Lebesgue-almost every `x ∈ ℝ^d`. -/
theorem ae_measure_sub_preimage_eq_zero_of_volume_eq_zero {d : ℕ}
    (N : Set (Fin d → ℝ)) (hN_meas : MeasurableSet N) (hN0 : volume N = 0)
    (ν : Measure (Fin d → ℝ)) [SigmaFinite ν] :
    ∀ᵐ x ∂volume, ν ((fun y => x - y) ⁻¹' N) = 0 := by
  have hmeas_prod : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      N.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 - p.2)) :=
    (measurable_const.indicator hN_meas).comp (measurable_fst.sub measurable_snd)
  have hfn_meas : Measurable (fun x : Fin d → ℝ => ν ((fun y => x - y) ⁻¹' N)) := by
    have hEq : (fun x : Fin d → ℝ => ν ((fun y => x - y) ⁻¹' N)) =
        fun x => ∫⁻ y, N.indicator (fun _ => (1 : ℝ≥0∞)) (x - y) ∂ν := by
      ext x
      have hpre : MeasurableSet ((fun y => x - y) ⁻¹' N) :=
        (measurable_const.sub measurable_id) hN_meas
      rw [← lintegral_indicator_one hpre]
      rfl
    rw [hEq]
    exact hmeas_prod.lintegral_prod_right'
  have hint0 : ∫⁻ x, ν ((fun y => x - y) ⁻¹' N) ∂volume = 0 := by
    have h1 : ∫⁻ x, ν ((fun y => x - y) ⁻¹' N) ∂volume =
        ∫⁻ x, ∫⁻ y, N.indicator (fun _ => (1 : ℝ≥0∞)) (x - y) ∂ν ∂volume := by
      congr 1; ext x
      have hpre : MeasurableSet ((fun y => x - y) ⁻¹' N) :=
        (measurable_const.sub measurable_id) hN_meas
      rw [← lintegral_indicator_one hpre]
      rfl
    rw [h1, lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have h2 : ∀ y : Fin d → ℝ,
        ∫⁻ x, N.indicator (fun _ => (1 : ℝ≥0∞)) (x - y) ∂volume = 0 := by
      intro y
      have hpre : MeasurableSet ((fun x => x - y) ⁻¹' N) :=
        (measurable_id.sub measurable_const) hN_meas
      have hEq : ∫⁻ x, N.indicator (fun _ => (1 : ℝ≥0∞)) (x - y) ∂volume =
          ∫⁻ x, ((fun x => x - y) ⁻¹' N).indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume := rfl
      have hsub_add : (fun x : Fin d → ℝ => x - y) ⁻¹' N = (fun x => x + (-y)) ⁻¹' N := by
        ext x; simp [sub_eq_add_neg]
      rw [hEq, lintegral_indicator_const hpre 1, one_mul, hsub_add, measure_preimage_add_right, hN0]
    simp [h2]
  exact (lintegral_eq_zero_iff hfn_meas).mp hint0

/-! ### Theorem 2' (Half-Density Obstruction on the Essential Closure `Ω*`) -/

/-- **Theorem 2' (Essential-Closure Half-Density Obstruction, all `d ≥ 1`):**
    Sharpens Theorem 2 from `closure Ω` to the smaller essential closure `essClosure Ω`:
    if `Ω ⊂ ℝ^d` is bounded, measurable, nowhere dense, and weakly tiles `Ωᶜ` with respect to
    a symmetric locally finite σ-finite Borel measure `ν`, then
    `volume Ω ≤ volume (essClosure Ω \ Ω)`, hence `2 * volume Ω ≤ volume (essClosure Ω)`. -/
theorem half_density_essClosure_of_nowhereDense_symmetric_weakTile
    {d : ℕ} (Ω : Set (Fin d → ℝ)) (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) (hnd : IsNowhereDense Ω)
    (ν : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν] [SigmaFinite ν]
    (hsym : ν.map Neg.neg = ν)
    (hwt : ∀ᵐ x ∂volume, ν ((fun t => x - t) ⁻¹' Ω) = if x ∈ Ω then 0 else 1) :
    volume Ω ≤ volume (essClosure Ω \ Ω) := by
  let Ωstar : Set (Fin d → ℝ) := essClosure Ω
  let N : Set (Fin d → ℝ) := Ω \ Ωstar
  have hN_meas : MeasurableSet N := hm.diff (isClosed_essClosure Ω).measurableSet
  have hN0 : volume N = 0 := volume_diff_essClosure_eq_zero Ω
  have hN_ae : ∀ᵐ x ∂volume, ν ((fun t => x - t) ⁻¹' N) = 0 :=
    ae_measure_sub_preimage_eq_zero_of_volume_eq_zero N hN_meas hN0 ν
  -- Everywhere lower bound 1 ≤ ν (x - Ω*)
  have hstar_ge : ∀ x : Fin d → ℝ, (1 : ℝ≥0∞) ≤ ν ((fun t => x - t) ⁻¹' Ωstar) := by
    let fstar : (Fin d → ℝ) → ℝ≥0∞ := fun x => ν ((fun t => x - t) ⁻¹' Ωstar)
    have hfstar_usc : UpperSemicontinuous fstar :=
      usc_measure_sub_preimage Ωstar (isCompact_essClosure Ω hb) ν
    let S : Set (Fin d → ℝ) := {x | (1 : ℝ≥0∞) ≤ fstar x}
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff]
      have hc : Sᶜ = {x | fstar x < 1} := by ext x; simp [S]
      rw [hc]
      exact hfstar_usc.isOpen_preimage 1
    let C : Set (Fin d → ℝ) := closure Ω
    have hdiff_open : IsOpen (Cᶜ \ S) := isClosed_closure.isOpen_compl.sdiff hS_closed
    have hdiff_null : volume (Cᶜ \ S) = 0 := by
      have hae : ∀ᵐ x ∂volume,
          (ν ((fun t => x - t) ⁻¹' Ω) = if x ∈ Ω then 0 else 1) ∧
          ν ((fun t => x - t) ⁻¹' N) = 0 := hwt.and hN_ae
      have hsub : Cᶜ \ S ⊆ {x | ¬ ((ν ((fun t => x - t) ⁻¹' Ω) = if x ∈ Ω then 0 else 1) ∧
          ν ((fun t => x - t) ⁻¹' N) = 0)} := by
        rintro x ⟨hxC, hxS⟩ ⟨heq, hNzero⟩
        have hxΩ : x ∉ Ω := fun h => hxC (subset_closure h)
        rw [if_neg hxΩ] at heq
        have hcov : (fun t => x - t) ⁻¹' Ω ⊆
            ((fun t => x - t) ⁻¹' Ωstar) ∪ ((fun t => x - t) ⁻¹' N) := by
          intro t ht
          by_cases hst : x - t ∈ Ωstar
          · exact Or.inl hst
          · exact Or.inr ⟨ht, hst⟩
        have h1 : (1 : ℝ≥0∞) ≤ fstar x := by
          calc (1 : ℝ≥0∞) = ν ((fun t => x - t) ⁻¹' Ω) := heq.symm
            _ ≤ ν (((fun t => x - t) ⁻¹' Ωstar) ∪ ((fun t => x - t) ⁻¹' N)) :=
                measure_mono hcov
            _ ≤ fstar x + ν ((fun t => x - t) ⁻¹' N) := measure_union_le _ _
            _ = fstar x + 0 := by rw [hNzero]
            _ = fstar x := add_zero _
        exact hxS h1
      exact measure_mono_null hsub (ae_iff.mp hae)
    have hCc_sub_S : Cᶜ ⊆ S :=
      Set.sdiff_eq_empty.mp ((hdiff_open.measure_eq_zero_iff volume).mp hdiff_null)
    have hclCc_univ : closure Cᶜ = Set.univ := by
      rw [closure_compl, (hnd : interior C = ∅), compl_empty]
    intro x
    exact hS_closed.closure_subset_iff.mpr hCc_sub_S (by rw [hclCc_univ]; trivial)
  -- Repeat the symmetric Fubini/Tonelli step with D* = Ω* \ Ω
  let D : Set (Fin d → ℝ) := Ωstar \ Ω
  have hD_meas : MeasurableSet D := (isClosed_essClosure Ω).measurableSet.diff hm
  have hD_ge_on_Ω : ∀ᵐ x ∂volume, x ∈ Ω → (1 : ℝ≥0∞) ≤ ν ((fun t => x - t) ⁻¹' D) := by
    filter_upwards [hwt] with x hx hxΩ
    rw [if_pos hxΩ] at hx
    have hsplit : (fun t => x - t) ⁻¹' Ωstar ⊆
        ((fun t => x - t) ⁻¹' Ω) ∪ ((fun t => x - t) ⁻¹' D) := by
      intro t ht
      by_cases hΩ : x - t ∈ Ω
      · exact Or.inl hΩ
      · exact Or.inr ⟨ht, hΩ⟩
    calc (1 : ℝ≥0∞) ≤ ν ((fun t => x - t) ⁻¹' Ωstar) := hstar_ge x
      _ ≤ ν (((fun t => x - t) ⁻¹' Ω) ∪ ((fun t => x - t) ⁻¹' D)) := measure_mono hsplit
      _ ≤ ν ((fun t => x - t) ⁻¹' Ω) + ν ((fun t => x - t) ⁻¹' D) := measure_union_le _ _
      _ = 0 + ν ((fun t => x - t) ⁻¹' D) := by rw [hx]
      _ = ν ((fun t => x - t) ⁻¹' D) := zero_add _
  have hstep1 : volume Ω ≤ ∫⁻ x in Ω, ν ((fun t => x - t) ⁻¹' D) ∂volume := by
    calc volume Ω = ∫⁻ _ in Ω, (1 : ℝ≥0∞) ∂volume := by simp
      _ ≤ ∫⁻ x in Ω, ν ((fun t => x - t) ⁻¹' D) ∂volume := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' hm]
        filter_upwards [hD_ge_on_Ω] with x hx hxΩ
        exact hx hxΩ
  have hmeas_ind : ∀ (A B : Set (Fin d → ℝ)), MeasurableSet A → MeasurableSet B →
      Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        A.indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
        B.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 - p.2)) := by
    intro A B hA hB
    exact ((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd))
  have hconv_eq : ∀ (A B : Set (Fin d → ℝ)), MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, ν ((fun t => x - t) ⁻¹' B) ∂volume =
      ∫⁻ t, volume (A ∩ ((fun x => x - t) ⁻¹' B)) ∂ν := by
    intro A B hA hB
    have h1 : ∫⁻ x in A, ν ((fun t => x - t) ⁻¹' B) ∂volume =
        ∫⁻ x, ∫⁻ t, A.indicator (fun _ => (1 : ℝ≥0∞)) x *
          B.indicator (fun _ => (1 : ℝ≥0∞)) (x - t) ∂ν ∂volume := by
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
          fun s => ∫⁻ y, D.indicator (fun _ => (1 : ℝ≥0∞)) y *
            Ω.indicator (fun _ => (1 : ℝ≥0∞)) (y - s) ∂volume := by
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
      rw [if_neg hyD.2] at hy
      exact hy
    rw [lintegral_congr_ae hae]
    simp
  calc volume Ω ≤ ∫⁻ x in Ω, ν ((fun t => x - t) ⁻¹' D) ∂volume := hstep1
    _ = ∫⁻ y in D, ν ((fun s => y - s) ⁻¹' Ω) ∂volume := hstep2
    _ = volume D := hstep3

/-! ### Continuity of Convolution with an Absolutely Continuous Measure -/

/-- For any bounded measurable set `Ω ⊂ ℝ^d` and locally finite measure `ν_ac ≪ volume`,
    the convolution density `x ↦ ν_ac ((fun y => x - y) ⁻¹' Ω)` is continuous everywhere. -/
theorem continuousAt_ac_sub_preimage {d : ℕ} (Ω : Set (Fin d → ℝ))
    (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (ν_ac : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν_ac]
    (hac : ν_ac ≪ volume) (x₀ : Fin d → ℝ) :
    ContinuousAt (fun x : Fin d → ℝ => ν_ac ((fun y => x - y) ⁻¹' Ω)) x₀ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Fin d → ℝ)
  let R' : ℝ := max R 1
  have hΩ_sub : Ω ⊆ closedBall (0 : Fin d → ℝ) R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 1))
  let M : Set (Fin d → ℝ) := closedBall x₀ (1 + R')
  let μ : Measure (Fin d → ℝ) := ν_ac.restrict M
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact isBounded_closedBall.measure_lt_top⟩
  have hμ_ac : μ ≪ volume := Measure.AbsolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous hac
  have hμ_wd : volume.withDensity (μ.rnDeriv volume) = μ :=
    Measure.withDensity_rnDeriv_eq μ volume hμ_ac
  let f : (Fin d → ℝ) → ℝ := fun y => (μ.rnDeriv volume y).toReal
  have hf_int : Integrable f volume := by
    refine ⟨(Measure.measurable_rnDeriv μ volume).ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∀ y, ‖f y‖ₑ ≤ μ.rnDeriv volume y := by
      intro y
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    calc ∫⁻ y, ‖f y‖ₑ ∂volume
        ≤ ∫⁻ y, μ.rnDeriv volume y ∂volume := lintegral_mono hle
      _ < ⊤ := Measure.lintegral_rnDeriv_lt_top μ volume
  have hpre_sub_M : ∀ x ∈ ball x₀ 1, (fun y => x - y) ⁻¹' Ω ⊆ M := by
    intro x hx y hy
    rw [mem_closedBall]
    have h1 : dist (x - y) 0 ≤ R' := mem_closedBall.mp (hΩ_sub hy)
    have h2 : dist x x₀ < 1 := mem_ball.mp hx
    calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
      _ = dist (x - y) 0 + dist x x₀ := by simp [dist_eq_norm, norm_sub_rev]
      _ ≤ R' + 1 := by linarith
      _ = 1 + R' := add_comm _ _
  have hval : ∀ x ∈ ball x₀ 1,
      ν_ac ((fun y => x - y) ⁻¹' Ω) =
      ENNReal.ofReal (∫ z in Ω, f (x - z) ∂volume) := by
    intro x hx
    have hsubM : (fun y => x - y) ⁻¹' Ω ⊆ M := hpre_sub_M x hx
    have hpre_meas : MeasurableSet ((fun y => x - y) ⁻¹' Ω) :=
      (measurable_const.sub measurable_id) hm
    have h1 : ν_ac ((fun y => x - y) ⁻¹' Ω) = μ ((fun y => x - y) ⁻¹' Ω) := by
      rw [Measure.restrict_apply hpre_meas, inter_eq_left.mpr hsubM]
    rw [h1, ← hμ_wd, withDensity_apply _ hpre_meas]
    have h2 : ∫⁻ y in (fun y => x - y) ⁻¹' Ω, μ.rnDeriv volume y ∂volume =
        ∫⁻ z in Ω, μ.rnDeriv volume (x - z) ∂volume := by
      have hEq1 : ∫⁻ y in (fun y => x - y) ⁻¹' Ω, μ.rnDeriv volume y ∂volume =
          ∫⁻ y, ((fun y => x - y) ⁻¹' Ω).indicator (μ.rnDeriv volume) y ∂volume :=
        (lintegral_indicator hpre_meas _).symm
      have hEq2 : ∫⁻ z in Ω, μ.rnDeriv volume (x - z) ∂volume =
          ∫⁻ z, Ω.indicator (fun z => μ.rnDeriv volume (x - z)) z ∂volume :=
        (lintegral_indicator hm _).symm
      rw [hEq1, hEq2]
      have hchange := MeasureTheory.lintegral_sub_left_eq_self
        (fun z => Ω.indicator (fun w => μ.rnDeriv volume (x - w)) z) (μ := volume) x
      rw [← hchange]
      congr 1; ext y
      by_cases hy : x - y ∈ Ω <;> simp [hy]
    rw [h2]
    have hae_fin : ∀ᵐ z ∂(volume.restrict Ω), μ.rnDeriv volume (x - z) ≠ ⊤ := by
      have hlt : ∀ᵐ y ∂volume, μ.rnDeriv volume y < ⊤ := Measure.rnDeriv_lt_top μ volume
      have hshift : ∀ᵐ z ∂volume, μ.rnDeriv volume (x - z) < ⊤ := by
        have hcomp : Measure.map (fun z : Fin d → ℝ => x - z) volume = volume := by
          have hsub : (fun z : Fin d → ℝ => x - z) = (fun w => x + w) ∘ (fun z => -z) := by
            ext z; simp [sub_eq_add_neg]
          rw [hsub, ← Measure.map_map (measurable_const_add x) measurable_neg,
            Measure.map_neg_eq_self, map_add_left_eq_self]
        have hlt' : ∀ᵐ y ∂(Measure.map (fun z : Fin d → ℝ => x - z) volume),
            μ.rnDeriv volume y < ⊤ := by
          rwa [hcomp]
        exact ae_of_ae_map (measurable_const.sub measurable_id).aemeasurable hlt'
      filter_upwards [ae_restrict_of_ae hshift] with z hz
      exact hz.ne
    have hofReal : ∫⁻ z in Ω, μ.rnDeriv volume (x - z) ∂volume =
        ∫⁻ z in Ω, ENNReal.ofReal (f (x - z)) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [hae_fin] with z hz
      exact (ENNReal.ofReal_toReal hz).symm
    rw [hofReal]
    have hf_shift_int : Integrable (fun z => f (x - z)) (volume.restrict Ω) := by
      have hf_sub : Integrable (fun z => f (x - z)) volume := hf_int.comp_sub_left x
      exact hf_sub.integrableOn
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_shift_int
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
  -- Show x ↦ ∫ z in Ω, f (x - z) is continuous at x₀ via L¹ approximation by compactly supported C⁰
  have hreal_cont : ContinuousAt (fun x : Fin d → ℝ => ∫ z in Ω, f (x - z) ∂volume) x₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨g, hg_supp, hg_approx, hg_cont, hg_int⟩ :=
      hf_int.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by linarith)
    have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
    have hvol_lt : volume Ω < ⊤ := hb.measure_lt_top
    let V : ℝ := (volume Ω).toReal + 1
    have hV_pos : 0 < V := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / (3 * V)) (by positivity)
    refine ⟨δ, hδ_pos, fun x hx => ?_⟩
    rw [Real.dist_eq]
    have hf_x : Integrable (fun z => f (x - z)) (volume.restrict Ω) :=
      (hf_int.comp_sub_left x).integrableOn
    have hf_0 : Integrable (fun z => f (x₀ - z)) (volume.restrict Ω) :=
      (hf_int.comp_sub_left x₀).integrableOn
    have hg_x : Integrable (fun z => g (x - z)) (volume.restrict Ω) :=
      (hg_int.comp_sub_left x).integrableOn
    have hg_0 : Integrable (fun z => g (x₀ - z)) (volume.restrict Ω) :=
      (hg_int.comp_sub_left x₀).integrableOn
    have htri : |∫ z in Ω, f (x - z) ∂volume - ∫ z in Ω, f (x₀ - z) ∂volume| ≤
        (∫ z in Ω, ‖f (x - z) - g (x - z)‖ ∂volume) +
        (∫ z in Ω, ‖g (x - z) - g (x₀ - z)‖ ∂volume) +
        (∫ z in Ω, ‖g (x₀ - z) - f (x₀ - z)‖ ∂volume) := by
      rw [← integral_sub hf_x hf_0]
      have hpw : ∀ z, ‖f (x - z) - f (x₀ - z)‖ ≤
          ‖f (x - z) - g (x - z)‖ + ‖g (x - z) - g (x₀ - z)‖ + ‖g (x₀ - z) - f (x₀ - z)‖ := by
        intro z
        calc ‖f (x - z) - f (x₀ - z)‖
            = ‖(f (x - z) - g (x - z)) + (g (x - z) - g (x₀ - z)) + (g (x₀ - z) - f (x₀ - z))‖ := by
              ring_nf
          _ ≤ ‖(f (x - z) - g (x - z)) + (g (x - z) - g (x₀ - z))‖ + ‖g (x₀ - z) - f (x₀ - z)‖ :=
              norm_add_le _ _
          _ ≤ ‖f (x - z) - g (x - z)‖ + ‖g (x - z) - g (x₀ - z)‖ + ‖g (x₀ - z) - f (x₀ - z)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
      calc |∫ z in Ω, (f (x - z) - f (x₀ - z)) ∂volume|
          ≤ ∫ z in Ω, ‖f (x - z) - f (x₀ - z)‖ ∂volume := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun z => f (x - z) - f (x₀ - z))
        _ ≤ ∫ z in Ω, (‖f (x - z) - g (x - z)‖ + ‖g (x - z) - g (x₀ - z)‖ +
              ‖g (x₀ - z) - f (x₀ - z)‖) ∂volume := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            · exact ((hf_x.sub hg_x).norm.add (hg_x.sub hg_0).norm).add (hg_0.sub hf_0).norm
            · exact Eventually.of_forall hpw
        _ = (∫ z in Ω, ‖f (x - z) - g (x - z)‖ ∂volume) +
            (∫ z in Ω, ‖g (x - z) - g (x₀ - z)‖ ∂volume) +
            (∫ z in Ω, ‖g (x₀ - z) - f (x₀ - z)‖ ∂volume) := by
            have h1i : Integrable (fun z => ‖f (x - z) - g (x - z)‖) (volume.restrict Ω) :=
              (hf_x.sub hg_x).norm
            have h2i : Integrable (fun z => ‖g (x - z) - g (x₀ - z)‖) (volume.restrict Ω) :=
              (hg_x.sub hg_0).norm
            have h3i : Integrable (fun z => ‖g (x₀ - z) - f (x₀ - z)‖) (volume.restrict Ω) :=
              (hg_0.sub hf_0).norm
            have h12i : Integrable (fun z => ‖f (x - z) - g (x - z)‖ + ‖g (x - z) - g (x₀ - z)‖)
                (volume.restrict Ω) := h1i.add h2i
            rw [integral_add h12i h3i, integral_add h1i h2i]
    have hterm1 : ∫ z in Ω, ‖f (x - z) - g (x - z)‖ ∂volume ≤ ε / 3 := by
      calc ∫ z in Ω, ‖f (x - z) - g (x - z)‖ ∂volume
          ≤ ∫ z, ‖f (x - z) - g (x - z)‖ ∂volume :=
            setIntegral_le_integral ((hf_int.sub hg_int).norm.comp_sub_left x)
              (Eventually.of_forall fun _ => norm_nonneg _)
        _ = ∫ y, ‖f y - g y‖ ∂volume :=
            MeasureTheory.integral_sub_left_eq_self (fun y => ‖f y - g y‖) volume x
        _ ≤ ε / 3 := hg_approx
    have hterm3 : ∫ z in Ω, ‖g (x₀ - z) - f (x₀ - z)‖ ∂volume ≤ ε / 3 := by
      calc ∫ z in Ω, ‖g (x₀ - z) - f (x₀ - z)‖ ∂volume
          = ∫ z in Ω, ‖f (x₀ - z) - g (x₀ - z)‖ ∂volume := by
            congr 1; ext z; exact norm_sub_rev _ _
        _ ≤ ∫ z, ‖f (x₀ - z) - g (x₀ - z)‖ ∂volume :=
            setIntegral_le_integral ((hf_int.sub hg_int).norm.comp_sub_left x₀)
              (Eventually.of_forall fun _ => norm_nonneg _)
        _ = ∫ y, ‖f y - g y‖ ∂volume :=
            MeasureTheory.integral_sub_left_eq_self (fun y => ‖f y - g y‖) volume x₀
        _ ≤ ε / 3 := hg_approx
    have hterm2 : ∫ z in Ω, ‖g (x - z) - g (x₀ - z)‖ ∂volume < ε / 3 := by
      have hpw_g : ∀ z, ‖g (x - z) - g (x₀ - z)‖ ≤ ε / (3 * V) := by
        intro z
        have hdist : dist (x - z) (x₀ - z) < δ := by
          simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hx
        exact (by simpa [Real.dist_eq] using hδ hdist : ‖g (x - z) - g (x₀ - z)‖ < ε / (3 * V)).le
      have hconst_int : Integrable (fun _ : Fin d → ℝ => ε / (3 * V)) (volume.restrict Ω) :=
        integrableOn_const hvol_lt.ne
      calc ∫ z in Ω, ‖g (x - z) - g (x₀ - z)‖ ∂volume
          ≤ ∫ _ in Ω, (ε / (3 * V)) ∂volume :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hconst_int
              (Eventually.of_forall hpw_g)
        _ = (volume Ω).toReal * (ε / (3 * V)) := by
            simp [Measure.real]
        _ < V * (ε / (3 * V)) := by
            apply mul_lt_mul_of_pos_right _ (by positivity)
            linarith
        _ = ε / 3 := by field_simp
    linarith
  have hcont_ofReal : ContinuousAt (fun x : Fin d → ℝ =>
      ENNReal.ofReal (∫ z in Ω, f (x - z) ∂volume)) x₀ :=
    ENNReal.continuous_ofReal.continuousAt.comp hreal_cont
  refine hcont_ofReal.congr ?_
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  exact (hval x hx).symm

/-! ### Theorem 3C (Singular-Continuous Obstruction on `Ω*`) & Corollary 3D -/

/-- **Theorem 3C (Singular-Continuous Everywhere Lower Bound on `Ω*`, all `d ≥ 1`):**
    Let `Ω ⊂ ℝ^d` be ANY bounded measurable nowhere dense set weakly tiling `Ωᶜ` with respect to
    `ν = ν_d + ν_ac + ν_sc`, where `ν_d = ∑' n, c n • dirac (t n)` is locally finite purely atomic,
    `ν_ac ≪ volume` is locally finite absolutely continuous, and `ν_sc` is locally finite (hence
    σ-finite). Then for **every** `x₀ ∈ essClosure Ω`,
    `1 ≤ ν_sc ((fun y => x₀ - y) ⁻¹' essClosure Ω)`. -/
theorem one_le_singCont_essClosure_conv_of_nowhereDense_weakTile
    {d : ℕ} (Ω : Set (Fin d → ℝ)) (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) (hnd : IsNowhereDense Ω)
    (c : ℕ → ℝ≥0∞) (t : ℕ → Fin d → ℝ)
    (ν_ac ν_sc : Measure (Fin d → ℝ))
    [IsLocallyFiniteMeasure ν_ac] [IsLocallyFiniteMeasure ν_sc]
    (hν_d_lf : IsLocallyFiniteMeasure (Measure.sum (fun n => c n • Measure.dirac (t n))))
    (hac : ν_ac ≪ volume)
    (hwt : ∀ᵐ x ∂volume,
      (Measure.sum (fun n => c n • Measure.dirac (t n)) + ν_ac + ν_sc) ((fun y => x - y) ⁻¹' Ω) =
      if x ∈ Ω then 0 else 1) :
    ∀ x₀ ∈ essClosure Ω, (1 : ℝ≥0∞) ≤ ν_sc ((fun y => x₀ - y) ⁻¹' essClosure Ω) := by
  let ν_d : Measure (Fin d → ℝ) := Measure.sum (fun n => c n • Measure.dirac (t n))
  let C : Set (Fin d → ℝ) := closure Ω
  let Ωstar : Set (Fin d → ℝ) := essClosure Ω
  let N_null : Set (Fin d → ℝ) := Ω \ Ωstar
  have hC_compact : IsCompact C := hb.isCompact_closure
  have hstar_compact : IsCompact Ωstar := isCompact_essClosure Ω hb
  have hN_meas : MeasurableSet N_null := hm.diff (isClosed_essClosure Ω).measurableSet
  have hN0 : volume N_null = 0 := volume_diff_essClosure_eq_zero Ω
  have hN_ae : ∀ᵐ x ∂volume, ν_sc ((fun y => x - y) ⁻¹' N_null) = 0 :=
    ae_measure_sub_preimage_eq_zero_of_volume_eq_zero N_null hN_meas hN0 ν_sc
  have hf_sc_usc : UpperSemicontinuous (fun x : Fin d → ℝ => ν_sc ((fun y => x - y) ⁻¹' Ωstar)) :=
    usc_measure_sub_preimage Ωstar hstar_compact ν_sc
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Fin d → ℝ)
  let R' : ℝ := max R 1
  have hΩ_sub : Ω ⊆ closedBall (0 : Fin d → ℝ) R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 1))
  intro x₀ hx₀
  -- Step 1: h_ac(x) = ν_ac(x - Ω) is continuous at x₀ and vanishes at x₀ ∈ essClosure Ω
  let h_ac : (Fin d → ℝ) → ℝ≥0∞ := fun x => ν_ac ((fun y => x - y) ⁻¹' Ω)
  have hh_cont : ContinuousAt h_ac x₀ := continuousAt_ac_sub_preimage Ω hb hm ν_ac hac x₀
  have hh_zero : h_ac x₀ = 0 := by
    by_contra hne0
    have hpos : 0 < h_ac x₀ := pos_iff_ne_zero.mpr hne0
    have hev : ∀ᶠ x in 𝓝 x₀, 0 < h_ac x := hh_cont.eventually (lt_mem_nhds hpos)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hΩr_pos : 0 < volume (Ω ∩ ball x₀ r) := hx₀ r hr
    have hbad : Ω ∩ ball x₀ r ⊆ {x | ¬ ((ν_d + ν_ac + ν_sc) ((fun y => x - y) ⁻¹' Ω) =
        if x ∈ Ω then 0 else 1)} := by
      rintro x ⟨hxΩ, hxB⟩ heq
      rw [if_pos hxΩ] at heq
      have hle : h_ac x ≤ (ν_d + ν_ac + ν_sc) ((fun y => x - y) ⁻¹' Ω) := by
        simp only [Measure.add_apply]
        exact le_trans le_add_self le_self_add
      rw [heq, nonpos_iff_eq_zero] at hle
      exact (hball (mem_ball.mp hxB)).ne' hle
    have h0 := measure_mono_null hbad (ae_iff.mp hwt)
    exact hΩr_pos.ne' h0
  -- Step 2: Show 1 - ε ≤ ν_sc (x₀ - Ω*) for every ε ∈ (0, 1)
  suffices hε : ∀ ε : ℝ≥0∞, 0 < ε → ε < 1 →
      1 - ε ≤ ν_sc ((fun y => x₀ - y) ⁻¹' Ωstar) by
    by_contra hlt
    push Not at hlt
    let a := ν_sc ((fun y => x₀ - y) ⁻¹' Ωstar)
    let gap := (1 : ℝ≥0∞) - a
    have hgap_pos : 0 < gap := tsub_pos_of_lt hlt
    have hgap_le : gap ≤ 1 := tsub_le_self
    have hhalf_pos : 0 < gap / 2 := ENNReal.div_pos hgap_pos.ne' (by norm_num)
    have hhalf_lt : gap / 2 < gap :=
      ENNReal.half_lt_self hgap_pos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hgap_le)
    have hhalf_lt1 : gap / 2 < 1 := hhalf_lt.trans_le hgap_le
    have hbound : 1 - gap / 2 ≤ a := hε (gap / 2) hhalf_pos hhalf_lt1
    have h1 : 1 ≤ a + gap / 2 := by
      calc (1 : ℝ≥0∞) = (1 - gap / 2) + gap / 2 := (tsub_add_cancel_of_le hhalf_lt1.le).symm
        _ ≤ a + gap / 2 := add_le_add hbound le_rfl
    have h2 : a + gap / 2 < 1 := by
      have ha_add : a + gap = 1 := add_tsub_cancel_of_le hlt.le
      rw [← ha_add]
      exact ENNReal.add_lt_add_left (ne_top_of_lt (hlt.trans_le le_top)) hhalf_lt
    exact not_lt.mpr h1 h2
  intro ε hε_pos hε_lt1
  let η : ℝ≥0∞ := ε / 2
  have hη_pos : 0 < η := ENNReal.div_pos hε_pos.ne' (by norm_num)
  have hη_lt1 : η < 1 := (ENNReal.half_lt_self hε_pos.ne' (ne_top_of_lt (hε_lt1.trans_le le_top))).trans hε_lt1
  have hη_add : η + η = ε := ENNReal.add_halves ε
  -- Shrink ball around x₀ so h_ac(x) < η on ball x₀ r₁
  have hev_ac : ∀ᶠ x in 𝓝 x₀, h_ac x < η :=
    hh_cont.eventually (gt_mem_nhds (by rw [hh_zero]; exact hη_pos))
  obtain ⟨r₀, hr₀, hball_ac⟩ := Metric.eventually_nhds_iff.mp hev_ac
  let r₁ : ℝ := min r₀ 1
  have hr₁_pos : 0 < r₁ := lt_min hr₀ one_pos
  -- Tail mass of ν_d on M = closedBall x₀ (1 + R') is < η
  let M : Set (Fin d → ℝ) := closedBall x₀ (1 + R')
  have hM_fin : ν_d M < ⊤ := isBounded_closedBall.measure_lt_top
  have hM_meas : MeasurableSet M := isClosed_closedBall.measurableSet
  let g : ℕ → ℝ≥0∞ := fun n => if t n ∈ M then c n else 0
  have hM_sum : ∑' n, g n = ν_d M := by
    simp only [g, ν_d, Measure.sum_apply _ hM_meas, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hM_meas]
    congr 1; ext n
    by_cases htm : t n ∈ M <;> simp [htm]
  have hsum_ne_top : (∑' n, g n) ≠ ⊤ := by rw [hM_sum]; exact hM_fin.ne
  have hN_exists : ∃ N : ℕ, (∑' k, g (N + k)) < η := by
    have htend_part : Tendsto (fun N => ∑ n ∈ Finset.range N, g n) atTop (𝓝 (∑' n, g n)) :=
      ENNReal.summable.hasSum.tendsto_sum_nat
    by_cases htot0 : (∑' n, g n) = 0
    · exact ⟨0, by simpa [htot0] using hη_pos⟩
    · have hlt_tot : (∑' n, g n) - η < ∑' n, g n :=
        ENNReal.sub_lt_self hsum_ne_top htot0 hη_pos.ne'
      obtain ⟨N, hN⟩ := (htend_part.eventually (lt_mem_nhds hlt_tot)).exists
      refine ⟨N, ?_⟩
      have hsplit : (∑ n ∈ Finset.range N, g n) + (∑' k, g (N + k)) = ∑' n, g n := by
        apply le_antisymm
        · rw [ENNReal.tsum_eq_iSup_nat (f := fun k => g (N + k)), ENNReal.add_iSup]
          refine iSup_le fun m => ?_
          rw [← Finset.sum_range_add g N m]
          exact ENNReal.sum_le_tsum (Finset.range (N + m))
        · rw [ENNReal.tsum_eq_iSup_nat]
          refine iSup_le fun m => ?_
          calc ∑ n ∈ Finset.range m, g n
              ≤ ∑ n ∈ Finset.range (N + m), g n :=
                Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left m N))
            _ = (∑ n ∈ Finset.range N, g n) + ∑ k ∈ Finset.range m, g (N + k) :=
                Finset.sum_range_add g N m
            _ ≤ (∑ n ∈ Finset.range N, g n) + ∑' k, g (N + k) :=
                add_le_add le_rfl (ENNReal.sum_le_tsum (Finset.range m))
      by_contra hge
      push Not at hge
      have h1 : (∑' n, g n) - η + η < (∑ n ∈ Finset.range N, g n) + ∑' k, g (N + k) :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_lt (hη_lt1.trans_le le_top)) hN hge
      rw [hsplit] at h1
      exact not_lt.mpr le_tsub_add h1
  obtain ⟨N, hN⟩ := hN_exists
  -- Dense open set W = ball x₀ r₁ \ F where F = C ∪ ⋃_{n < N} (C + t n) is closed nowhere dense
  let F : Set (Fin d → ℝ) := C ∪ ⋃ n ∈ Finset.range N, (fun z => z + t n) '' C
  have hF_closed : IsClosed F := by
    refine isClosed_closure.union ((Finset.finite_toSet _).isClosed_biUnion fun n _ => ?_)
    exact (hC_compact.image (continuous_id.add continuous_const)).isClosed
  have hF_nd : IsNowhereDense F := by
    have hmeag : IsMeagre F := by
      refine hnd.closure.isMeagre.union (isMeagre_biUnion (Finset.countable_toSet _) fun n _ => ?_)
      exact ((Homeomorph.addRight (t n)).isInducing.isNowhereDense_image hnd.closure).isMeagre
    rw [IsNowhereDense, hF_closed.closure_eq]
    by_contra hne
    exact not_isMeagre_of_isOpen isOpen_interior (Set.nonempty_iff_ne_empty.mpr hne)
      (hmeag.mono interior_subset)
  let W : Set (Fin d → ℝ) := ball x₀ r₁ \ F
  have hW_open : IsOpen W := isOpen_ball.sdiff hF_closed
  let S : Set (Fin d → ℝ) := {x | 1 - ε ≤ ν_sc ((fun y => x - y) ⁻¹' Ωstar)}
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff]
    have hc : Sᶜ = {x | ν_sc ((fun y => x - y) ⁻¹' Ωstar) < 1 - ε} := by
      ext x; simp only [S, mem_compl_iff, mem_ofPred_eq, not_le]
    rw [hc]
    exact hf_sc_usc.isOpen_preimage (1 - ε)
  have hWS_null : volume (W \ S) = 0 := by
    have hae : ∀ᵐ x ∂volume,
        ((ν_d + ν_ac + ν_sc) ((fun y => x - y) ⁻¹' Ω) = if x ∈ Ω then 0 else 1) ∧
        ν_sc ((fun y => x - y) ⁻¹' N_null) = 0 := hwt.and hN_ae
    have hsub : W \ S ⊆ {x | ¬ (((ν_d + ν_ac + ν_sc) ((fun y => x - y) ⁻¹' Ω) =
        if x ∈ Ω then 0 else 1) ∧ ν_sc ((fun y => x - y) ⁻¹' N_null) = 0)} := by
      rintro x ⟨⟨hxB, hxF⟩, hxS⟩ ⟨heq, hNzero⟩
      have hxC : x ∉ C := fun h => hxF (Or.inl h)
      have hxΩ : x ∉ Ω := fun h => hxC (subset_closure h)
      rw [if_neg hxΩ] at heq
      have hxB1 : x ∈ ball x₀ 1 := ball_subset_ball (min_le_right r₀ 1) hxB
      have hxBr0 : dist x x₀ < r₀ := (mem_ball.mp hxB).trans_le (min_le_left r₀ 1)
      have hac_lt : ν_ac ((fun y => x - y) ⁻¹' Ω) < η := hball_ac hxBr0
      have hνd_lt : ν_d ((fun y => x - y) ⁻¹' Ω) < η := by
        have hmeas_C : MeasurableSet ((fun y => x - y) ⁻¹' C) :=
          (continuous_const.sub continuous_id).measurable isClosed_closure.measurableSet
        have hterm0 : ∀ n < N, c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C) = 0 := by
          intro n hn
          rw [Measure.dirac_apply' _ hmeas_C]
          have hnotmem : t n ∉ (fun y => x - y) ⁻¹' C := by
            intro hmem
            apply hxF; right; simp only [mem_iUnion]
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
              have h1 : dist (x - t (N + k)) 0 ≤ R' :=
                mem_closedBall.mp (closure_minimal hΩ_sub isClosed_closedBall hmem)
              have h2 : dist x x₀ < 1 := mem_ball.mp hxB1
              calc dist (t (N + k)) x₀ ≤ dist (t (N + k)) x + dist x x₀ := dist_triangle _ _ _
                _ = dist (x - t (N + k)) 0 + dist x x₀ := by simp [dist_eq_norm, norm_sub_rev]
                _ ≤ R' + 1 := by linarith
                _ = 1 + R' := add_comm _ _
            simp [g, htnM]
          · simp [indicator_of_notMem hmem]
        have hsplit_term : (∑ n ∈ Finset.range N, c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C)) +
            (∑' k, c (N + k) * Measure.dirac (t (N + k)) ((fun y => x - y) ⁻¹' C)) =
            ∑' n, c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C) := by
          let u : ℕ → ℝ≥0∞ := fun n => c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C)
          apply le_antisymm
          · rw [ENNReal.tsum_eq_iSup_nat (f := fun k => u (N + k)), ENNReal.add_iSup]
            refine iSup_le fun m => ?_
            rw [← Finset.sum_range_add u N m]
            exact ENNReal.sum_le_tsum (Finset.range (N + m))
          · rw [ENNReal.tsum_eq_iSup_nat]
            refine iSup_le fun m => ?_
            calc ∑ n ∈ Finset.range m, u n
                ≤ ∑ n ∈ Finset.range (N + m), u n :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left m N))
              _ = (∑ n ∈ Finset.range N, u n) + ∑ k ∈ Finset.range m, u (N + k) :=
                  Finset.sum_range_add u N m
              _ ≤ (∑ n ∈ Finset.range N, u n) + ∑' k, u (N + k) :=
                  add_le_add le_rfl (ENNReal.sum_le_tsum (Finset.range m))
        calc ν_d ((fun y => x - y) ⁻¹' Ω)
            ≤ ν_d ((fun y => x - y) ⁻¹' C) := measure_mono (preimage_mono subset_closure)
          _ = ∑' n, c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C) := by
              simp only [ν_d, Measure.sum_apply _ hmeas_C, Measure.smul_apply, smul_eq_mul]
          _ = (∑ n ∈ Finset.range N, c n * Measure.dirac (t n) ((fun y => x - y) ⁻¹' C)) +
              (∑' k, c (N + k) * Measure.dirac (t (N + k)) ((fun y => x - y) ⁻¹' C)) :=
              hsplit_term.symm
          _ = ∑' k, c (N + k) * Measure.dirac (t (N + k)) ((fun y => x - y) ⁻¹' C) := by
              rw [Finset.sum_eq_zero (fun n hn => hterm0 n (Finset.mem_range.mp hn)), zero_add]
          _ ≤ ∑' k, g (N + k) := ENNReal.tsum_le_tsum hterm_le
          _ < η := hN
      have hsum_eq : ν_d ((fun y => x - y) ⁻¹' Ω) + ν_ac ((fun y => x - y) ⁻¹' Ω) +
          ν_sc ((fun y => x - y) ⁻¹' Ω) = 1 := by
        simpa [Measure.add_apply] using heq
      have hsc_star : ν_sc ((fun y => x - y) ⁻¹' Ω) ≤ ν_sc ((fun y => x - y) ⁻¹' Ωstar) := by
        have hcov : (fun y => x - y) ⁻¹' Ω ⊆
            ((fun y => x - y) ⁻¹' Ωstar) ∪ ((fun y => x - y) ⁻¹' N_null) := by
          intro y hy
          by_cases hst : x - y ∈ Ωstar
          · exact Or.inl hst
          · exact Or.inr ⟨hy, hst⟩
        calc ν_sc ((fun y => x - y) ⁻¹' Ω)
            ≤ ν_sc (((fun y => x - y) ⁻¹' Ωstar) ∪ ((fun y => x - y) ⁻¹' N_null)) :=
              measure_mono hcov
          _ ≤ ν_sc ((fun y => x - y) ⁻¹' Ωstar) + ν_sc ((fun y => x - y) ⁻¹' N_null) :=
              measure_union_le _ _
          _ = ν_sc ((fun y => x - y) ⁻¹' Ωstar) := by rw [hNzero, add_zero]
      have hsc_ge : 1 - ε ≤ ν_sc ((fun y => x - y) ⁻¹' Ωstar) := by
        rw [tsub_le_iff_left]
        calc (1 : ℝ≥0∞)
            = ν_d ((fun y => x - y) ⁻¹' Ω) + ν_ac ((fun y => x - y) ⁻¹' Ω) +
                ν_sc ((fun y => x - y) ⁻¹' Ω) := hsum_eq.symm
          _ ≤ (η + η) + ν_sc ((fun y => x - y) ⁻¹' Ωstar) :=
              add_le_add (add_le_add hνd_lt.le hac_lt.le) hsc_star
          _ = ε + ν_sc ((fun y => x - y) ⁻¹' Ωstar) := by rw [hη_add]
      exact hxS hsc_ge
    exact measure_mono_null hsub (ae_iff.mp hae)
  have hW_sub_S : W ⊆ S :=
    Set.sdiff_eq_empty.mp (((hW_open.sdiff hS_closed).measure_eq_zero_iff volume).mp hWS_null)
  have hx₀_clW : x₀ ∈ closure W := by
    rw [Metric.mem_closure_iff]
    intro r hr
    let B' := ball x₀ (min r r₁)
    have hB'_ne : B'.Nonempty := ⟨x₀, mem_ball_self (lt_min hr hr₁_pos)⟩
    have hB'_not_sub : ¬ (B' ⊆ F) := by
      intro hsub
      have hne : (interior F).Nonempty := hB'_ne.mono (interior_maximal hsub isOpen_ball)
      have hint : interior F = ∅ := by
        have := hF_nd; rw [IsNowhereDense, hF_closed.closure_eq] at this; exact this
      rw [hint] at hne; exact hne.ne_empty rfl
    obtain ⟨y, hyB', hyF⟩ := Set.not_subset.mp hB'_not_sub
    exact ⟨y, ⟨(mem_ball.mp hyB').trans_le (min_le_right r r₁), hyF⟩,
      by rw [dist_comm]; exact (mem_ball.mp hyB').trans_le (min_le_left r r₁)⟩
  exact hS_closed.closure_subset_iff.mpr hW_sub_S hx₀_clW

/-- **Corollary 3D (No Purely-Atomic + Absolutely-Continuous Weak Tiling of ANY Positive-Measure
    Bounded Nowhere Dense Set, all `d ≥ 1`):**
    Every weak-tiling measure `ν = ν_d + ν_ac + ν_sc` of a bounded measurable nowhere dense set
    `Ω ⊂ ℝ^d` of positive Lebesgue measure MUST have a nonzero singular continuous part `ν_sc ≠ 0`.
    In particular, no measure of the form `ν_d + ν_ac` (purely atomic + absolutely continuous)
    can weakly tile `Ωᶜ` in any dimension `d ≥ 1`. -/
theorem not_atomicPlusAC_weakTile_of_isNowhereDense
    {d : ℕ} (Ω : Set (Fin d → ℝ)) (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) (hnd : IsNowhereDense Ω) (hpos : 0 < volume Ω)
    (c : ℕ → ℝ≥0∞) (t : ℕ → Fin d → ℝ)
    (ν_ac : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν_ac]
    (hν_d_lf : IsLocallyFiniteMeasure (Measure.sum (fun n => c n • Measure.dirac (t n))))
    (hac : ν_ac ≪ volume) :
    ¬ (∀ᵐ x ∂volume,
      (Measure.sum (fun n => c n • Measure.dirac (t n)) + ν_ac) ((fun y => x - y) ⁻¹' Ω) =
      if x ∈ Ω then 0 else 1) := by
  intro hwt
  have hwt' : ∀ᵐ x ∂volume,
      (Measure.sum (fun n => c n • Measure.dirac (t n)) + ν_ac + (0 : Measure (Fin d → ℝ)))
        ((fun y => x - y) ⁻¹' Ω) = if x ∈ Ω then 0 else 1 := by
    simpa using hwt
  obtain ⟨x₀, hx₀⟩ := nonempty_essClosure_of_pos_volume Ω hpos
  have hge := one_le_singCont_essClosure_conv_of_nowhereDense_weakTile
    Ω hb hm hnd c t ν_ac 0 hν_d_lf hac hwt' x₀ hx₀
  simp at hge

end CompactWeakTile
