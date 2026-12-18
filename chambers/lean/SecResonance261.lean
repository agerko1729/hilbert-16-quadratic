import SecForward261

/-! On the one-direction locus the only possible obstruction
to monotone secant advance is a positive double angular root. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
variable {a b h d s : ℝ} {f : Coeff}

def threshold (a b h : ℝ) := (a+2*b-1)*h/(a+3*b)

theorem Gap.threshold (hg : Gap a b h) : ell a b h (SecWeak.threshold a b h)=0 := by
  have hv : 0<a+3*b := by linarith only [hg.1,hg.bpos]
  unfold ell SecWeak.threshold
  field_simp;ring

theorem Gap.mono (hg : Gap a b h) : StrictMono (ell a b h) :=
  fun _ _ ht => sub_lt_sub_right (mul_lt_mul_of_pos_left ht (by linarith only [hg.1,hg.bpos])) _

theorem lift_threshold (hg : Gap a b h) (hd : 0<d) (he : d≤threshold a b h)
    (hδ : ∀ c∈Icc d (threshold a b h), delta (S a b h c)<0)
    (hf : Hopf.approaches f (S a b h d)) (ho : (field f).cycles.encard=1) :
    Hopf.approaches f base := by
  let s := threshold a b h
  have ht := forward hg he hδ hf ho
  have hc : Continuous (S a b h) := continuousS continuous_const continuous_const continuous_const continuous_id
  have hh := (continuous_delta.comp hc).continuousAt.eventually_lt_const (hδ s ⟨he,le_rfl⟩)
  obtain ⟨c,hc,ha,hk⟩ := ((eventually_mem_nhdsWithin (s:=Ioi s)).and
    (((hc.tendsto s).eventually ht.near).and hh |>.filter_mono nhdsWithin_le_nhds)).exists
  have hm : Matched a b h c := ⟨hg,hk,(hd.trans_le he).trans hc,hg.threshold ▸ hg.mono hc⟩
  exact hm.reaches.mp (ha.approaches hm.available)

theorem reverse_delta (a b h d : ℝ) : delta (S a b (-h) (-d))=delta (S a b h d) := by
  simp [S,delta,Binary.delta];ring

theorem positive_wing (hn : delta (S a b h d)<0) (hh : d<h) :
    ∀ z ≥ (0:ℝ), 0<cubic a b h d z := by
  intro z hz
  have hw := negative_wing ((reverse_delta a b h d).trans_lt hn) (neg_lt_neg hh) (-z) (neg_nonpos.mpr hz)
  unfold cubic at hw ⊢;linarith only [hw]

theorem wing_delta (hd : 0≤d) (hh : ∀ z ≥ (0:ℝ), 0<cubic a b h d z) : delta (S a b h d)<0 := by
  rw [←reverse_delta a b h d]
  apply delta_wing (neg_nonpos.mpr hd)
  intro z hz;have he := hh (-z) (neg_nonneg.mpr hz)
  unfold cubic at he ⊢;linarith only [he]

theorem decreasing_wing (hd : 0≤d) (hs : d<s) (hn : ∀ z ≥ (0:ℝ), 0≤cubic a b h s z) :
    delta (S a b h d)<0 := by
  apply wing_delta hd
  intro z hz
  have he := hn z hz
  unfold cubic at he ⊢
  linarith only [he,hs,mul_le_mul_of_nonneg_right hs.le (sq_nonneg z)]

structure Wall (a b h d r t : ℝ) : Prop where
  gap : Gap a b h
  dpos : 0<d
  neg : r<0
  pos : 0<t
  sum : d=r+2*t
  mid : 1+b-a=t^2+2*r*t
  value : h-d= -r*t^2

theorem Wall.cubic {r t : ℝ} (w : Wall a b h d r t) (z : ℝ) :
    SecWeak.cubic a b h d z=(z-r)*(z-t)^2 := by
  unfold SecWeak.cubic;linear_combination -z^2*w.sum+z*w.mid+w.value

theorem Wall.down {r t : ℝ} (w : Wall a b h d r t) {s : ℝ} (hs : 0≤s) (hd : s<d) :
    delta (S a b h s)<0 := by
  apply decreasing_wing hs hd
  intro z hz;rw [w.cubic]
  exact mul_nonneg (sub_nonneg.mpr (w.neg.le.trans hz)) (sq_nonneg _)

theorem wall_of_zero (hg : Gap a b h) (hd : 0<d) (hh : d<h) (he : delta (S a b h d)=0) :
    ∃ r t, Wall a b h d r t := by
  obtain ⟨r,x,u,h₁,h₂,h₃⟩ := factor a b h d
  have ha := h₃ 0
  have hb := h₃ 1
  have hc := h₃ (-1)
  unfold cubic at ha hb hc
  have hmid : 1+b-a=u+x*r := by linarith only [hb,hc]
  have hval : h-d= -r*u := by linarith only [ha]
  rw [h₂,mul_eq_zero,sq_eq_zero_iff] at he
  rcases he with he|he
  · have hq : u=(x/2)^2 := by linarith only [he]
    rw [hq] at hmid hval
    have hr : r<0 := neg_pos.mp (pos_of_mul_pos_left (hval.symm.trans_gt (sub_pos.mpr hh)) (sq_nonneg _))
    exact ⟨r,x/2,hg,hd,hr,by linarith only [hd,h₁,hr],by linarith only [h₁],
      by linarith only [hmid],hval⟩
  have hq : u=(x-r)*r := by linarith only [he]
  rw [hq] at hmid hval
  have hv : h-d= -(x-r)*r^2 := by linarith only [hval]
  have hr : x-r<0 := neg_pos.mp (pos_of_mul_pos_left (hv.symm.trans_gt (sub_pos.mpr hh)) (sq_nonneg _))
  exact ⟨x-r,r,hg,hd,hr,by linarith only [hd,h₁,hr],by linarith only [h₁],
    by linarith only [hmid],hv⟩

theorem obstruction (hg : Gap a b h) (hd : delta (S a b h d)<0) (hp : 0<d) (he : ell a b h d<0)
    (hf : Hopf.approaches f (S a b h d)) (ho : (field f).cycles.encard=1) :
    Hopf.approaches f base ∨ ∃ s r t, d<s ∧ ell a b h s≤0 ∧ Wall a b h s r t := by
  have ht := hg.threshold
  let k := threshold a b h
  have hdk : d<k := hg.mono.lt_iff_lt.mp (he.trans_eq ht.symm)
  by_cases hu : ∀ c∈Icc d k, delta (S a b h c)<0
  · exact .inl (lift_threshold hg hp hdk.le hu hf ho)
  push Not at hu
  obtain ⟨c,hc,hn⟩ := hu
  have hi : Continuous (fun c => delta (S a b h c)) := continuous_delta.comp
    (continuousS continuous_const continuous_const continuous_const continuous_id)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hc.1 hi.continuousOn ⟨hd.le,hn⟩
  have hds : d<s := hs.1.lt_of_ne (by rintro rfl;exact hd.ne he)
  have hsk : s≤k := hs.2.trans hc.2
  have hpos := hp.trans hds
  have hneg : ell a b h s ≤0 := (hg.mono.monotone hsk).trans_eq ht
  have hv : 0<a+3*b := by linarith only [hg.1,hg.bpos]
  have hsh : s<h := by
    unfold ell at hneg
    rcases lt_or_ge (a+2*b) 1 with hm|hm
    · have h₁ : s<1-a-2*b := by
        apply lt_of_mul_lt_mul_left _ hv.le
        linarith only [hneg,mul_lt_mul_of_neg_left (abs_lt.mp hg.small).1 (sub_neg.mpr hm)]
      have h₂ : s<1 := by linarith only [h₁,hg.1,hg.bpos]
      have hδ := delta_derivative (h:=h) (show s^2<3*(1+b-a) by
        linarith only [h₁,hm,hg.bpos,mul_lt_mul_of_pos_left h₂ hpos])
      exact (hδ.ne he).elim
    by_contra! hle
    linarith only [mul_pos (add_pos zero_lt_one hg.bpos) hpos,
      mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hm),hneg]
  obtain ⟨r,t,hw⟩ := wall_of_zero hg hpos hsh he
  exact .inr ⟨s,r,t,hds,hneg,hw⟩

end Chambers.SecWeak
