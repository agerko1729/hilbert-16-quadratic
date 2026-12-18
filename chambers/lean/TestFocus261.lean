import TestNormal261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open FourCycles.Focus.General (R K mode Quad D4_formula)
variable {f : Coeff}

def vary (f : Coeff) (d : ℝ) : Coeff :=
  ![f 0,f 1,f 2,f 3,f 4,f 5+d,f 6,f 7,f 8,f 9,f 10,f 11]
theorem vary_limit (f : Coeff) : Tendsto (vary f) (𝓝 0) (𝓝 f) := by
  have he : vary f 0=f := by ext i; fin_cases i <;> simp [vary]
  have hc : Continuous (vary f) := by
    apply continuous_pi; intro i; fin_cases i <;> simp [vary] <;> fun_prop
  simpa [he] using hc.tendsto 0

theorem Normal.varied (h : Normal f) (a : ℝ) :
    Normal (vary f a) ∧ det (vary f a) 0=det f 0 ∧ tr (vary f a) 0=tr f 0 := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa [vel,hom,vary] using h.zero
  all_goals simp [vary,h.xx,h.xy,h.yy,h.pole,det,tr]

def ratio (f : Coeff) := f 8/f 7
def height (f : Coeff) := Real.sqrt (det f 0)/f 7
def osc (f : Coeff) : Quad :=
  let u := ratio f
  let v := height f
  ⟨f 3,(f 4+(1-2*f 3)*u)/v,((f 3-1)*u^2-f 4*u+f 5)/v^2,0,1,-u/v⟩

theorem Normal.osc_eq (h : Normal f) (ht : tr f 0=0) (hd : 0<det f 0) :
    mode (field f) 0 = osc f := by
  have he : -f 1=f 8 := by simp [tr] at ht; linarith
  have hr : R (field f) 0 = ratio f := by simp [R,field,FourCycles.Poly.dx,he,ratio]
  have hk : K (field f) 0 = height f := by
    rw [K,FourCycles.Confinement.freq,field_det]
    simp [field,FourCycles.Poly.dx,height]
  have hv : height f ≠ 0 := (div_pos (Real.sqrt_pos.mpr hd) h.pole).ne'
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,
    FourCycles.Focus.General.back,FourCycles.Focus.General.frame,hr,hk]
  simp [FourCycles.Focus.General.original,field,osc,h.xx,h.xy,h.yy]
  repeat' constructor
  all_goals field_simp <;> ring

def rate (f : Coeff) := (f 4-(1+2*f 3)*ratio f)/(height f)^3

theorem Normal.difference (h : Normal f) (ht : tr f 0=0) (hd : 0<det f 0) (u : ℝ) :
    Hopf.first (vary f u) 0=Hopf.first f 0+rate f*u := by
  obtain ⟨hn,he,hr⟩ := h.varied u
  rw [Hopf.first,Hopf.first,hn.osc_eq (hr.trans ht) (he.symm ▸ hd),h.osc_eq ht hd,D4_formula,D4_formula]
  have hv : height (vary f u)=height f := by rw [height,he]; rfl
  have hw : ratio (vary f u)=ratio f := rfl
  simp only [osc,hv,hw,rate]
  simp [vary]
  ring

theorem Normal.positive (h : Normal f) (hh : cone (unpack f))
    (ht : tr f 0=0) (hd : 0<det f 0) : 0<Hopf.first f 0 := by
  have hv := h.pole.ne'
  have ha : rate f ≠ 0 := by
    unfold rate
    refine div_ne_zero ?_ (pow_ne_zero _ (div_pos (Real.sqrt_pos.mpr hd) h.pole).ne')
    intro he
    unfold ratio at he
    field_simp at he
    have hp : 0 < f 4*(1+2*f 3)*(-f 8*f 7) := hh.1
    have hu : f 4*f 7=(1+2*f 3)*f 8 := by linarith only [he]
    rw [show f 4*(1+2*f 3)*(-f 8*f 7) = -(f 4*f 7)*((1+2*f 3)*f 8) by ring,←hu] at hp
    linarith only [hp,sq_nonneg (f 4*f 7)]
  have hc := (vary_limit f).eventually (persistence hh)
  have hn : ∀ᶠ u in 𝓝 (0:ℝ), 0 ≤ Hopf.first f 0+rate f*u := by
    filter_upwards [hc] with u hu
    rw [←h.difference ht hd]
    obtain ⟨hb,he,hz⟩ := h.varied u
    exact hb.nonneg hu (hz.trans ht) (he.symm ▸ hd)
  rcases lt_or_gt_of_ne ha with ha|ha
  · obtain ⟨u,hu,hp⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
    linarith only [hu,mul_neg_of_neg_of_pos ha (show 0<u from hp)]
  obtain ⟨u,hu,hp⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))).and self_mem_nhdsWithin).exists
  linarith only [hu,mul_neg_of_pos_of_neg ha (show u<0 from hp)]

end Chambers.Tests
