import SctRemaining261
import AscendRootsMap261

/-! A generic representative suffices for a regular
    signed-sink nest. Its normalized parameters obey
    the strict low-index residue and size bounds. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (Sole)
open FourCycles (Params)
open Bautin (model)
variable {f g : Coeff} {p : Params} {u m : Plane} {A : Matrix2}

def onlyAt (f : Coeff) (u : Plane) := vel f u=0 ∧ 0<det f u ∧
  ∀ n, vel f n=0 → n≠u → det f n<0
def loneSink (f : Coeff) (u : Plane) := onlyAt f u ∧ tr f u<0

theorem loneSink.push (h : loneSink f m) (hp : Pushes A u f g) : loneSink g (act A m+u) := by
  have he:=hp.eigenvalues m
  refine ⟨⟨by rw [hp.forward,h.1.1,act_zero],he.2.symm ▸ h.1.2.1,?_⟩,he.1.trans_lt h.2⟩
  intro p hz hn
  obtain ⟨q,rfl⟩ := Wheel.surj_frame hp p
  rw [(hp.eigenvalues _).2]
  exact h.1.2.2 _ ((Wheel.frame_zeros hp _).mp hz) (by rintro rfl;exact hn rfl)

theorem loneSink.scale {s : ℝ} (h : loneSink f m) (hs : 0<s) : loneSink (s • f) m := by
  have he (n : Plane) : vel (s • f) n=s • vel f n := smul_hom ..
  refine ⟨⟨by rw [he,h.1.1,smul_zero],by rw [smul_det];exact mul_pos (sq_pos_of_pos hs) h.1.2.1,?_⟩,?_⟩
  · intro n hz hn
    rw [smul_det];rw [he,smul_eq_zero] at hz
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hs) (h.1.2.2 n (hz.resolve_left hs.ne') hn)
  rw [smul_tr];exact mul_neg_of_pos_of_neg hs h.2

def Core (p : Params) (m : Plane) := p.indefinite ∧ p.nonexceptional ∧ deep p ∧
  0<m.2 ∧ loneSink (model p) m

def coreAccess (f : Coeff) := ∃ p m, Core p m ∧ JoinedIn U f (model p) ∧ sizes f 0=sizes (model p) m

theorem Face.generic_core (h : Face f) (hu : f∈U) (hv : Sole f) (ht : tr f 0<0)
    (hm : 1<(sizes f 0).2) (hn : Bridge.dual f≠0) : coreAccess f := by
  have he : ¬ shallow f := fun e => hm.not_ge (small_size (h.thin e hn hv ht).2)
  unfold shallow at he
  push Not at he
  obtain ⟨hB,w,hw⟩ := he
  let b := Binest.raw (Chart.process f)
  have hp : Pushes (Chart.shear f) (Chart.offset f) f b.make := by
    rw [Binest.make_raw (Chart.processed h.mixed h.level)]
    exact h.pushes
  have hq : w.params.q<1/2 := (hw.1.2.1.2.1).trans (by norm_num)
  let u := Chart.offset f
  have hs : 0<w.change.scale := inv_pos.mpr (mul_pos hB w.hs)
  have hl := (show loneSink f 0 from ⟨hv,ht⟩).push hp
  rw [act_zero,zero_add] at hl
  have he:=Ascend.push_model (p:=b) w
  refine ⟨w.params,w.change.map u,⟨h.positive.indefinite w,h.nonexcept (right_ne_zero_of_mul hn) w hq,
    hw,Tests.Roots.mot w h.height,(hl.scale hs).push he⟩,?_,?_⟩
  · have hh:= hp.joined (Chart.shear_direct h.mixed) hu
    exact hh.trans (Ascend.directed_model (p:=b) w hs hh.target_mem)
  rw [hp.sizes_eq 0,act_zero,zero_add,sizes_scale hs.ne']
  exact he.sizes_eq u

theorem Face.core (h : Face f) (hu : f∈U) (hv : Sole f) (ht : tr f 0<0)
    (hm : 1<(sizes f 0).2) : coreAccess f := by
  have hi := h.sector.infty.1
  have hh := (keep_size hu hv.1).and (h.near.and (hv.near (leading_of_good_infinity hi)))
  have hv' : Tendsto (Wheel.tilt f) (𝓝 0) (𝓝 f) := by simpa only [Wheel.tilt_base] using (Wheel.tilt_cont f).tendsto 0
  obtain ⟨u,hn,he,hh,hv'⟩ := ((Bridge.dual_tilt h.level hi h.vertical).and_eventually (hv'.eventually hh)).exists
  have hz : vel (Wheel.tilt f u) 0=0 := by simp [Wheel.tilt_vel,hv.1]
  obtain ⟨hj,he⟩:=he hz
  obtain ⟨p,m,hc,hk,hs⟩ := (hh h.level).generic_core hj.target_mem (hv' hz)
    ((Wheel.tilt_trace ..).trans_lt ht) (by rw [he];exact hm) hn
  exact ⟨p,m,hc,hj.trans hk,he.symm.trans hs⟩

theorem Base.backCarry.core {P : Base} (h : P.backCarry f) (hm : 1<(sizes f 0).2) :
    coreAccess (reverse f) := by
  obtain ⟨v,hz,t,ht,hj,he⟩ := h
  have hv := v.op.valid (neg_pos.mpr hz)
  have hh : |-t|<P.op.stop 0 := by rw [P.op_stop,abs_neg,abs_of_pos ht.1];exact ht.2
  have hp := hv.shears (-t)
  have hj := reverse_joins hj
  rw [←P.op_shear] at hj
  have hk := hp.joined P.op.detA hj.target_mem
  have he' : sizes (reverse f) 0=sizes (P.op.prepared (-t)) 0 := by
    have he' := hp.sizes_eq 0
    rw [act_zero,add_zero,P.op_shear,reverse_sizes] at he'
    exact (reverse_sizes _).trans (he.trans he')
  have hz : tr (P.op.prepared (-t)) 0<0 := by
    have hs := (hp.eigenvalues 0).1
    rw [act_zero,add_zero,mark] at hs
    exact hs.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos ht.1) (by positivity))
  obtain ⟨p,m,h,hg,he⟩ := (hv.backFace hh).core hk.target_mem (sole_push (hv.sole le_rfl _) hp) hz
    (by rw [←he',reverse_sizes];exact hm)
  exact ⟨p,m,h,(hj.trans hk).trans hg,he'.trans he⟩

end Chambers.Sct
