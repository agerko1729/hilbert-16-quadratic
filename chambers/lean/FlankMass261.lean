import FlankUnique261

/-! The velocity width is increasing below the mark. Comparing the
    area derivative against a single primitive bounds the closer root. -/
open Set FourCycles
noncomputable section
namespace ChamberInputs.Flank
variable {p : DoubleParams} {y m : ℝ}

def main (p : DoubleParams) (y : ℝ) := p.S y*(p.K*p.k+p.q*y)/y
def factorD (p : DoubleParams) (y : ℝ) := p.S y/y^2*(p.K-y)
def weight (g : DoubleParams.Graph p m) (y : ℝ) := (1-1/y)*g.W y
def scale (p : DoubleParams) := (-p.q)*p.k
theorem main_rate (hy : 0<y) : HasDerivAt (main p) (scale p*factorD p y) y := by
  have he := (p.S_deriv hy).mul (((hasDerivAt_id' y).const_mul p.q).const_add (p.K*p.k))
  refine (he.div (hasDerivAt_id' y) hy.ne').congr_deriv ?_
  simp only [Pi.mul_apply,mul_one]
  unfold factorD scale DoubleParams.k
  field_simp;ring
variable (g : DoubleParams.Graph p m)
theorem area_rate (hy : y∈Ioo g.l g.h) : HasDerivAt g.I (factorD p y*weight g y) y := by
  have ht := g.lp.trans hy.1
  refine (g.Id hy).congr_deriv ?_
  unfold DoubleParams.Fd DoubleParams.A factorD weight
  field_simp;ring

theorem weight_mono {x : ℝ} (hx : 1≤x) (hx' : g.l<x) (hy : y≤m) (h : x≤y) :
    weight g x≤weight g y := by
  have hh := g.W_incr.monotoneOn ⟨hx'.le,h.trans hy⟩ ⟨hx'.le.trans h,hy⟩ h
  have he : 0≤1-1/y := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le (hx.trans h))).mpr (hx.trans h))
  exact mul_le_mul (sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans_le hx) h) _) hh
    (g.Wp ⟨hx',(h.trans hy).trans_lt g.mark.2⟩).le he

include g in
theorem mass (hk : 1<p.K) (hq : p.q<0) (hm : p.K<m) : 0<p.K*p.k+p.q*m := by
  obtain ⟨x,hx⟩ := g.high_active hk hm
  have hb := hx.start
  have hy := zero_lt_one.trans_le hx.floor
  have h₁ := hx.bot.trans_lt hb
  have hK := hy.trans hb
  have hw : 0<weight g p.K := mul_pos (sub_pos.mpr ((div_lt_one hK).mpr hk))
    (g.Wp ⟨h₁,hm.trans g.mark.2⟩)
  have hs : 0<scale p := mul_pos (neg_pos.mpr hq) (by unfold DoubleParams.k;linarith only [hq])
  let D := fun t => scale p*g.I t-weight g p.K*main p t
  have hc : ContinuousOn D (Icc x m) :=
    (continuousOn_const.mul (g.Ic.mono (Icc_subset_Icc hx.bot g.mark.2.le))).sub
      (continuousOn_const.mul (fun _ ht => (main_rate (hy.trans_le ht.1)).continuousAt.continuousWithinAt))
  have he {t:ℝ} (ht : t∈Ioo x m) : HasDerivAt D (scale p*(factorD p t*(weight g t-weight g p.K))) t :=
    ((((area_rate g ⟨hx.bot.trans_lt ht.1,ht.2.trans g.mark.2⟩).const_mul (scale p)).sub
      ((main_rate (p:=p) (hy.trans ht.1)).const_mul (weight g p.K))).congr_deriv (by ring))
  have hg : AntitoneOn D (Icc x m) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
      (fun _ ht => (he (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(he ht).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos hs.le ?_
    have hx' := hx.bot.trans_lt ht.1
    have hp : 0≤p.S t/t^2 := div_nonneg (p.S_pos (hy.trans ht.1)).le (sq_nonneg _)
    rcases le_total t p.K with hl|hl
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (sub_nonneg.mpr hl))
        (sub_nonpos.mpr (weight_mono g (hx.floor.trans ht.1.le) hx' hm.le hl))
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hl))
      (sub_nonneg.mpr (weight_mono g hk.le h₁ ht.2.le hl))
  have ht := (hb.trans hm).le
  have hh := hg ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  have h₀ : 0<main p x := by
    refine div_pos (mul_pos (p.S_pos hy) ?_) hy
    unfold DoubleParams.k;linarith only [hK,mul_pos_of_neg_of_neg hq (sub_neg.mpr hb)]
  have h₂ : 0<g.I m := by
    have he := g.Idecr g.mark.1.le le_rfl (fun z hz => p.A_high hk (hm.trans hz.1))
    simpa using he ⟨le_rfl,g.mark.2.le⟩ ⟨g.mark.2.le,le_rfl⟩ g.mark.2
  unfold D at hh
  rw [hx.balance,mul_zero] at hh
  have he : 0<main p m := pos_of_mul_pos_right
    (by linarith only [hh,mul_pos hs h₂,mul_pos hw h₀]) hw.le
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (hK.trans hm)).mp he) (p.S_pos (hK.trans hm)).le
end ChamberInputs.Flank