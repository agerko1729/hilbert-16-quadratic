import SctLoose261

/-! On the sink side near an angular collision, all the
    clean cubic weak points can be detected by a strict
    multiplier test after radial detuning. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Wheel Chambers.Affine
open Node.Elliptic (Sole key push_tilt horizontal_tilt)
variable {f g : Coeff} {A : Matrix2} {t : ℝ} {P : Base}

theorem reverse_bias (f : Coeff) (t : ℝ) : reverse (bias f t)=bias (reverse f) (-t) := by
  ext i;fin_cases i <;> simp [reverse,bias,reflect] <;> ring
theorem reverse_tilt (f : Coeff) (p : Plane) : reverse (tilt f p)=tilt (reverse f) (-p.1,p.2) := by
  ext i;fin_cases i <;> simp [reverse,tilt,reflect] <;> ring
theorem reverse_twice (f : Coeff) : reverse (reverse f)=f := orient_twice (true,true) f

theorem noPair_pull (u : FourCycles.Conjugacy (field g) (field f)) (he : u.map 0=0)
    (h : noPair f) : noPair g := by
  intro G hG H hH
  have hh := h ⟨u.periodic hG.1,he ▸ FourCycles.Conjugacy.surrounds_map u.map hG.2⟩
    ⟨u.periodic hH.1,he ▸ FourCycles.Conjugacy.surrounds_map u.map hH.2⟩
  exact u.map.injective.image_injective hh

theorem reverse_thin (h : noPair f) : noPair (reverse f) := by
  have hp := noPair_pull (clockChange f (-1) (by norm_num)).symm rfl h
  rw [neg_one_smul] at hp
  have e := mirror_push (reverse f)
  rw [show reflect (reverse f)= -f from reflect_twice _] at e
  exact noPair_pull e.conjugacy (by change act mirror2 0+0=0;simp [act_zero]) hp

theorem frequent_high (h : Pushes A 0 f g) (hc : Sct.Face g) (hk : 0<g 10) (hv : g 10<2*g 3)
    (hs : Sole f) (ht : tr f 0<0) : ∃ᶠ v in 𝓝 (0:Plane), noPair (tilt (reverse f) v) := by
  have hi := hc.sector.infty.1
  have hl := leading_of_good_infinity (show ¬badInfinity f from fun e => hi (h.infinity e))
  have hg : Tendsto (tilt g) (𝓝 0) (𝓝 g) := by simpa only [tilt_base] using (tilt_cont g).tendsto 0
  have hf : Tendsto (fun v => tilt f (Node.Elliptic.trans A v)) (𝓝 0) (𝓝 f) := by
    have ha : Continuous (Node.Elliptic.trans A) := by unfold Node.Elliptic.trans Wheel.slope;fun_prop
    simpa only [Function.comp_def,show Node.Elliptic.trans A 0=0 by simp [Node.Elliptic.trans,Wheel.slope],tilt_base] using ((tilt_cont f).comp ha).tendsto 0
  have hx : Continuous (fun p : Coeff => p 10-2*p 3) := by fun_prop
  have hb : ∀ᶠ p in 𝓝 g, 0<p 10 ∧ p 10<2*p 3 := by
    filter_upwards [(continuous_apply 10).continuousAt.eventually_const_lt hk,
      hx.continuousAt.eventually_lt_const (sub_neg.mpr hv)] with p hp he
    exact ⟨hp,sub_neg.mp he⟩
  let V := fun v => (-(Node.Elliptic.trans A v).1,(Node.Elliptic.trans A v).2)
  have hV : Tendsto V (𝓝 0) (𝓝 0) := by
    have h₁ : Continuous V := by unfold V Node.Elliptic.trans Wheel.slope;fun_prop
    have h₂ : V 0=(0:Plane) := by simp [V,Node.Elliptic.trans,Wheel.slope]
    simpa only [h₂] using h₁.tendsto 0
  apply hV.frequently
  apply ((horizontal_tilt hc.level hi).and_eventually
    ((hg.eventually (hc.near.and hb)).and (hf.eventually (hs.near hl)))).mono
  rintro v ⟨hkey,⟨hc',hk,hv⟩,hh⟩
  rw [show tilt (reverse f) (V v)=reverse (tilt f (Node.Elliptic.trans A v)) from (reverse_tilt _ _).symm]
  apply reverse_thin
  exact forbidden (push_tilt h v) (hc' hc.level) hkey hk hv (hh (by simp [tilt_vel,hs.1]))
    ((tilt_trace _ _).trans_lt ht)

theorem frequent_bias (h : Pushes A 0 f g) (hc : Sct.Face g) (hk : 0<g 10) (hv : g 10<2*g 3)
    (hs : Sole f) (ht : tr f 0=0) (hl : LeadingRegular f) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ᶠ v in 𝓝 (0:Plane), noPair (tilt (bias (reverse f) d) v) := by
  filter_upwards [self_mem_nhdsWithin,(bias_limit g (-1)).eventually hc.near,
    (bias_limit f (-1)).eventually (hs.near hl)] with d hd hc' hs'
  rw [neg_one_mul] at hs' hc'
  have hG : Sct.Face (bias g (-d)) := hc' hc.level
  have hh : Sole (bias f (-d)) := hs' (by simp [bias_vel,hs.1])
  have he : tr (bias f (-d)) 0<0 := by rw [bias_tr,ht];linarith only [show 0<d from hd]
  have hv := frequent_high (push_bias h (-d)) hG hk hv hh he
  simpa only [reverse_bias,neg_neg] using hv

theorem Base.Valid.frequently (h : P.Valid) (hk : P.k<2*P.w) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ᶠ v in 𝓝 (0:Plane), noPair (tilt (bias P.op.W d) v) := by
  have hg := h.shears 0
  rw [P.start] at hg
  rw [Base.op_eq]
  exact frequent_bias hg (h.face le_rfl) h.slope hk h.loose.sole (SecWeak.origin ..).2.1 (h.gap.leading _)

theorem Base.Loose.high_clean (h : P.Loose) (hz : P.z<0) (hh : P.first<0) (hk : P.k<2*P.w) : P.Calm := by
  have hr : Rotor P.W := SecWeak.rotor ..
  have hv := h.op.valid (neg_pos.mpr hz)
  have hfreq := hv.frequently (by rw [P.op_w,P.op_k];exact hk)
  rw [P.op_op] at hfreq
  refine ⟨h,h.clean ?_,hh⟩
  intro K hK
  have hl : LeadingRegular P.W := h.gap.leading _
  have hbirth := weak_birth hr.base (SecWeak.origin ..).2.1 h.sole.2.1 (t:=2) (by rw [P.value];linarith only [hh])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  obtain ⟨d,hd,hf,⟨hl,hs⟩,⟨_,hdet⟩,G,hG,hsub⟩ := (eventually_mem_nhdsWithin.and (hfreq.and
    (((bias_limit P.W 1).eventually ((Zeros.leading_persists hl).and (h.sole.near hl))).and
      (((bias_limit P.W 2).eventually (nearby hl h.sole.simple h.sole.2.1)).and hbirth)))).exists
  rw [one_mul] at hs hl
  have hs := hs (hr.biased _).base
  have ht : 0<tr (bias P.W d) 0 := by rw [bias_tr,Base.W,(SecWeak.origin ..).2.1,zero_add];exact mul_pos two_pos hd
  exact hf (two_tilt hK hd (periodic_guard (hr.biased _) hdet hG.1.1.1 hG.1.2.2)
    (RegularRim.of_orbit hG.1.1.1) hsub ht hs.2.1 hl.1 hs.simple)

end Chambers.Sct
