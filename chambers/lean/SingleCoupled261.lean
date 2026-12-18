import SingleHand261
import FlankWest261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
variable {p : Offset.Raw} {m n : Plane}
theorem Strong.neighbours (h : Strong p) (hm : vel p.make m=0) (hy : 0<m.2)
    (ht : 0<tr p.make m) (hf : tr p.make m^2<4*det p.make m)
    (hn : m≠n) (hv : vel p.make n=0) (hd : 0<det p.make n) (hx : 0<n.2) :
    Narrow (field p.make) m := by
  by_contra ha
  let u := map_right p
  have ho : ¬Narrow (field (right p).make) (X m) := by
    intro hh
    apply ha
    rw [←mx_formula] at hh
    apply Narrow.unscale (by norm_num : (-1:ℝ) ≠ 0)
    simpa only [neg_one_smul] using Narrow.unpush u hh
  have hz (s : Plane) (he : vel p.make s=0) : vel (right p).make (X s)=0 := by
    rw [←mx_formula,u.forward,Node.neg_vel,he,neg_zero,act_zero]
  have hh : tr (right p).make (X m)<0 := by rw [right_trace];exact neg_neg_of_pos ht
  have hj : X m≠X n := by rw [←mx_formula,←mx_formula];exact u.conjugacy.map.injective.ne hn
  have hp := h.mirror
  have hb := hp.only_west (hz m hm) hy hh ho
  obtain ⟨w⟩ := hp.forces_roots hb (hz m hm) hy hh.ne ho
  have he := (Both.required w hb hp.q hp.log hp.gap (hz m hm) hy hh.ne
    (by rwa [right_trace,right_det,neg_sq]) hj (hz n hv) (by rwa [right_det]) ho).2.1
  exact he.not_ge hx.le
end Chambers.Tests
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel AlignMark
variable {f : Coeff} {n : Plane}
theorem Usable.compat (h : Usable f) (hs : vel f 0=0) (ht : 0<tr f 0)
    (hf : tr f 0^2<4*det f 0) (ha : Forward f 0) (hb : Forward f n)
    (hn : 0≠n) (hv : vel f n=0) (hd : 0<det f n) : noPair f := by
  by_contra hp
  have he : Tests.Robust f 0 := by
    intro G _ _ hh
    exact (hp (fun H hH J hJ => (hh _ hH.1 hH.2).symm.trans (hh _ hJ.1 hJ.2))).elim
  have hc := h.clean_at hs ht.ne' he
  obtain ⟨A,u,g,hA,hg,hrect,hq,hgap,hpol,hlog,hmix⟩ := h
  let p := Binest.raw g
  have hj : p.make=g := Binest.make_raw hrect
  have hm : Pushes A u f p.make := by rw [hj];exact hg
  have hy : Tests.Strong p := ⟨hq,hgap,hlog,by change 1+2*g 3≠0;intro h;apply hpol;linarith only [h],hmix⟩
  have hx := hy.neighbours ((frame_zeros hm _).mpr hs) (ha.push hm hA).upper
    ((hm.eigenvalues 0).1.symm ▸ ht) (by rwa [(hm.eigenvalues 0).1,(hm.eigenvalues 0).2])
    (hm.conjugacy.map.injective.ne hn) ((frame_zeros hm _).mpr hv) ((hm.eigenvalues n).2.symm ▸ hd) (hb.push hm hA).upper
  have hu := Tests.Narrow.unpush hm hx
  apply hp
  intro G hG H hH
  have hz := (field_eval _ _).trans hs
  exact hu (hc.belongs hz hG.1 hG.2) (hc.belongs hz hH.1 hH.2)

theorem coupled (hs : SimpleZeros f) (hi : ¬badInfinity f) (hf : tr f 0^2<4*det f 0)
    (ha : Forward f 0) (hb : Forward f n) (hn : n≠0) (hz : vel f n=0) (he : 0<det f n) :
    Testable f := by
  obtain ⟨b,h,hbij⟩ := Zeros.exists_bijections (leading_of_good_infinity hi) hs
  have hr := (h n hz).continuous.tendsto
  rw [(h n hz).start] at hr
  have hc := tendsto_id.prodMk_nhds hr
  have h₀ : Tendsto (fun g:Coeff => (g,(0:Plane))) (𝓝 f) (𝓝 (f,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have ht : Continuous (fun g:Coeff => tr g 0^2-4*det g 0) := by unfold tr det;fun_prop
  filter_upwards [hbij,h₀.eventually ha.near,hc.eventually hb.near,hr.eventually (eventually_ne_nhds hn),
    hc.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt he),
    ht.continuousAt.eventually_lt_const (sub_neg.mpr hf)] with g hg ha hb hn he hf hplus hu
  exact hu.compat hplus.1 hplus.2 (sub_neg.mp hf) ha hb hn.symm (hg.1 hz) he
end Chambers.Node.Elliptic