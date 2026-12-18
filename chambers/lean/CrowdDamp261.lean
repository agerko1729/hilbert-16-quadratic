import CrowdSpread261

/-! Two expressions for the reduced damping. Above the
centre the second form uses the remaining potential up
to the saddle. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
variable {w : Binest.Data} {v : ℝ}
def drive (w : Binest.Data) (v : ℝ) := freq w-w.P*v
def outer (w : Binest.Data) (v : ℝ) :=
  power w v*(w.P+surplus w/(w.A-v))/((w.X-v)*(-w.Y-v))
def force (w : Binest.Data) (v : ℝ) :=
  power w v*drive w v/((v-w.A)*(-w.Y-v))
def tension (w : Binest.Data) (v : ℝ) := force w v*Real.sqrt (tail w v)
def remain (w : Binest.Data) (v : ℝ) := (w.X-v)*Real.sqrt (tail w v)/normH w

namespace Roots
variable (h : Roots w)
include h
theorem exponent : 0<w.P := by unfold Binest.Data.P;linarith only [h.lo]
theorem kernel (hv : v∈Ioo 0 w.X) :
    damp w v= (2/w.q)*size w v*power w v*drive w v/((w.X-v)*(-w.Y-v)) := by
  have hp := (power_pos w hv.1).ne'
  have ha := (sub_pos.mpr hv.2).ne'
  have hb := (sub_pos.mpr (hv.2.trans h.xy)).ne'
  have hz := (h.size_pos (Ioo_subset_Ioc_self hv)).ne'
  have hh := (add_pos hv.1 h.B).ne'
  unfold damp rhythm steep Crowd.well Crowd.density H drive
  rw [show 1+w.B/v=(v+w.B)/v by field_simp [hv.1.ne']]
  field_simp [hv.1.ne',h.lo.ne']
theorem outer_eq (hv : v∈Ioo 0 w.A) : damp w v=(-2*theta w v/w.q)*normH w*outer w v := by
  have hx := hv.2.trans h.ax
  rw [h.kernel ⟨hv.1,hx⟩]
  unfold outer theta profile drive surplus
  field_simp [h.factor.ne',h.lo.ne',(sub_pos.mpr hv.2).ne',(sub_pos.mpr hx).ne',(sub_pos.mpr (hx.trans h.xy)).ne']
  ring
theorem remaining (hv : v∈Ioo w.A w.X) : 0<remain w v :=
  div_pos (mul_pos (sub_pos.mpr hv.2) (Real.sqrt_pos.mpr (h.tail_pos (Ioo_subset_Ioc_self hv)))) h.factor
theorem ratio_eq (hv : v∈Ioo w.A w.X) : remain w v^2+theta w v^2=1 := by
  have hh := h.tail_eq (h.A.trans hv.1)
  rw [←h.square ⟨h.X,le_rfl⟩,←h.square ⟨h.A.trans hv.1,hv.2.le⟩] at hh
  change normH w^2-profile w v^2=(w.X-v)^2*tail w v at hh
  unfold theta remain
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt (h.tail_pos (Ioo_subset_Ioc_self hv)).le,←add_div]
  exact (div_eq_one_iff_eq (pow_ne_zero _ h.factor.ne')).mpr (by linarith only [hh])
theorem inner_eq (hv : v∈Ioo w.A w.X) : damp w v=2*theta w v/(w.q*remain w v)*tension w v := by
  rw [h.kernel ⟨h.A.trans hv.1,hv.2⟩]
  have ha := (sub_pos.mpr hv.1).ne'
  have hb := (sub_pos.mpr hv.2).ne'
  have he := (sub_pos.mpr (hv.2.trans h.xy)).ne'
  have hk := (Real.sqrt_pos.mpr (h.tail_pos (Ioo_subset_Ioc_self hv))).ne'
  unfold theta profile remain tension force
  field_simp [h.lo.ne',h.factor.ne']

variable {d b : ℝ} (hd : d∈Ioc 0 w.B)
include hd

theorem surplus_le : surplus (Crowd.closer w d)≤surplus w := sub_le_sub_right (h.freq_le hd.2) _
theorem at_sheet (hb : 0≤surplus (Crowd.closer w d)) :
    damp (Crowd.closer w d) w.A≤damp w w.A := by
  have hu := h.closer hd.1
  have hs : size (Crowd.closer w d) w.A≤size w w.A := by
    have he := (h.size_range hd (Ioo_subset_Ioc_self h.mid) (r:=0) (s:=1) (by
      intro z hz
      rw [uIcc_self,mem_singleton_iff] at hz
      subst z;exact Ioc_subset_Icc_self (h.rate_mass hd h.A))).2
    nlinarith only [he,h.size_pos (Ioo_subset_Ioc_self h.mid)]
  rw [hu.kernel h.mid,h.kernel h.mid]
  change (2/w.q)*size (Crowd.closer w d) w.A*power w w.A*surplus (Crowd.closer w d)/((w.X-w.A)*(-w.Y-w.A))≤
    (2/w.q)*size w w.A*power w w.A*surplus w/((w.X-w.A)*(-w.Y-w.A))
  have hq := h.lo
  have hsize := h.size_pos (Ioo_subset_Ioc_self h.mid)
  have hp := power_pos w h.A
  have hX := sub_pos.mpr h.ax
  have hY := sub_pos.mpr (h.ax.trans h.xy)
  have he := h.surplus_le hd
  gcongr

theorem outside (hv : v∈Ioo 0 w.A) (hb : 0<b) (hle : b≤v)
    (hs : 0≤surplus (Crowd.closer w d)) (he : theta (Crowd.closer w d) b=theta w v) :
    damp (Crowd.closer w d) b≤damp w v := by
  let u := Crowd.closer w d
  have hu := h.closer hd.1
  have hq := h.lo
  have hP := h.exponent
  have ha := sub_pos.mpr hv.2
  have hX := sub_pos.mpr (hv.2.trans h.ax)
  have hY := sub_pos.mpr (hv.2.trans (h.ax.trans h.xy))
  have hbA := sub_pos.mpr (hle.trans_lt hv.2)
  have hbX := sub_pos.mpr (hle.trans_lt (hv.2.trans h.ax))
  have hbY := sub_pos.mpr (hle.trans_lt (hv.2.trans (h.ax.trans h.xy)))
  have h₁ := power_pos w hb
  have h₂ := power_pos w hv.1
  have hp : power w b≤power w v := Real.rpow_le_rpow hb.le hle (sub_nonneg.mpr h.hi.le)
  have hh : surplus u≤surplus w := h.surplus_le hd
  have hs' : 0≤surplus w := hs.trans hh
  have hsmall : 0≤outer u b := by
    change 0≤power w b*(w.P+surplus u/(w.A-b))/((w.X-b)*(-w.Y-b));positivity
  have hbig : outer u b≤outer w v := by
    change power w b*(w.P+surplus u/(w.A-b))/((w.X-b)*(-w.Y-b))≤
      power w v*(w.P+surplus w/(w.A-v))/((w.X-v)*(-w.Y-v))
    gcongr
  rw [hu.outer_eq ⟨hb,hle.trans_lt hv.2⟩,h.outer_eq hv,he]
  have hn : 0< -2*theta w v/w.q := div_pos (mul_pos_of_neg_of_neg (by norm_num)
    (h.neg_theta ⟨hv.1,hv.2.trans h.ax⟩ hv.2)) hq
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.norm_small hd) hn.le) hbig hsmall (mul_pos hn h.factor).le
end Roots
end Chambers.Fence.Crowd
