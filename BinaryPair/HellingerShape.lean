import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A sign criterion from a single change of curvature

The argument uses only interior mean value points, so no derivative of
either function is needed at zero.
-/

namespace BinaryPair

/-- A function meeting zero horizontally at one, nonnegative at zero,
stays nonnegative if its curvature cannot turn negative after being positive. -/
theorem nonneg_of_curvature_crossing {f g h : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc 0 1))
    (hd : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f (g x) x)
    (hdd : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt g (h x) x)
    (h0 : 0 ≤ f 0) (h1 : f 1 = 0) (hg : g 1 = 0)
    (hcross : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo x (1 : ℝ), 0 < h x → 0 ≤ h y)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 ≤ f x := by
  rcases hx.1.eq_or_lt with rfl | hx0
  · exact h0
  rcases hx.2.eq_or_lt with rfl | hx1
  · exact h1.ge
  by_contra! hf
  -- A negative value forces slopes of opposite signs on either side.
  obtain ⟨p, hp, hp'⟩ := exists_hasDerivAt_eq_slope f g hx0
    (hc.mono (fun _ hy => ⟨hy.1, hy.2.trans hx1.le⟩))
    (fun y hy => hd y ⟨hy.1, (hy.2.trans hx1).le⟩)
  obtain ⟨q, hq, hq'⟩ := exists_hasDerivAt_eq_slope f g hx1
    (hc.mono (fun _ hy => ⟨hx0.le.trans hy.1, hy.2⟩))
    (fun y hy => hd y ⟨hx0.trans hy.1, hy.2.le⟩)
  have hpneg : g p < 0 := by
    rw [hp']
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hf.trans_le h0)) (sub_pos.mpr hx0)
  have hqpos : 0 < g q := by
    rw [hq', h1]
    exact div_pos (sub_pos.mpr hf) (sub_pos.mpr hx1)
  -- A rise in the derivative followed by a fall to zero contradicts hcross.
  have hpq := hp.2.trans hq.1
  have hq0 := hx0.trans hq.1
  have hcg : ContinuousOn g (Set.Ioc 0 1) :=
    fun y hy => (hdd y hy).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope g h hpq
    (hcg.mono (fun _ hy => ⟨hp.1.trans_le hy.1, hy.2.trans hq.2.le⟩))
    (fun y hy => hdd y ⟨hp.1.trans hy.1, (hy.2.trans hq.2).le⟩)
  obtain ⟨v, hv, hv'⟩ := exists_hasDerivAt_eq_slope g h hq.2
    (hcg.mono (fun _ hy => ⟨hq0.trans_le hy.1, hy.2⟩))
    (fun y hy => hdd y ⟨hq0.trans hy.1, hy.2.le⟩)
  have hup : 0 < h u := by
    rw [hu']
    exact div_pos (sub_pos.mpr (hpneg.trans hqpos)) (sub_pos.mpr hpq)
  have hvn : h v < 0 := by
    rw [hv', hg]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hqpos) (sub_pos.mpr hq.2)
  exact not_le_of_gt hvn (hcross u ⟨hp.1.trans hu.1, hu.2.trans hq.2⟩ v
    ⟨hu.2.trans hv.1, hv.2⟩ hup)

end BinaryPair
