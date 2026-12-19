import AscendBasinParcel261
import HoldOrbit261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Lag
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J:ℝ}

variable {z:ℝ→Space}
theorem earlier (box:Box f S) (hf:(zeros f).Finite) (hz:Trajectory f z) (hw:0<(z 0).2)
    (ha:∀t≤0,affine (z t)∈S) (a:ℝ) (hn:a<0) (e:ℝ) (he:e≠0):
    ∃t<a,e*(affine (z t)).2<0:=by
  by_contra! hj
  let T:=S∩{x:Plane|0≤e*x.2}
  have hc:Box f T:=⟨box.toRotor,box.size.inter_right (isClosed_le continuous_const
    (continuous_const.mul continuous_snd)), fun x h=>box.moving x h.1,fun x h=>box.rate x h.1⟩
  obtain ⟨G,hG,hT⟩:=hc.backward hf (hz.shift (a-1)) (hz.height_pos hw _) (by
    intro t ht
    exact ⟨ha _ (by linarith),hj _ (by linarith)⟩)
  have h₀:=box.toRotor.clock_center hG (fun _ hx=>hc.rate _ (hT hx))
  obtain ⟨q,hq,hu,⟨T,hp,hper⟩,rfl⟩:=hG
  let L:FourCycles.Loop (field f):=⟨q,hq,hu,T,hp,hper⟩
  obtain ⟨⟨t,ht⟩,⟨u,hv⟩⟩:=FourCycles.Perko.Chart.frame.surrounds_level (show FourCycles.Surrounds (range L.z) 0 from h₀)
  rw [FourCycles.Perko.Chart.height,FourCycles.Perko.Chart.height] at ht hv
  rcases he.lt_or_gt with hn|hn
  · exact (mul_neg_of_neg_of_pos hn hv).not_ge (hT (mem_range_self u)).2
  exact (mul_neg_of_pos_of_neg hn ht).not_ge (hT (mem_range_self t)).2
theorem previous (box:Box f S) (hf:(zeros f).Finite) (hz:Trajectory f z) (hw:0<(z 0).2)
    (ha:∀t≤0,affine (z t)∈S) (ht:∀t≤0,0<spin f (affine (z t))):
    ∃ t, t<0 ∧ 0<(affine (z t)).1 ∧ (affine (z t)).2=0:=by
  obtain ⟨b,hb,hv⟩:=earlier box hf hz hw ha (-1) (by norm_num) (-1) (by norm_num)
  have hb':b<0:=by linarith
  obtain ⟨a,hab,ha⟩:=earlier box hf hz hw ha b hb' 1 one_ne_zero
  let y:=fun t => -(affine (z t)).2
  have hy (t):HasDerivAt y (-((z t).2*(vel f (affine (z t))).2)) t:=by
    have hv:HasDerivAt (fun t=>(affine (z t)).2) ((z t).2*(vel f (affine (z t))).2) t:=
      (hz.affine_rate (hz.height_pos hw t).ne').snd
    exact hv.fun_neg
  by_contra! hn
  have hc:=FourCycles.Excursion.upcross hab (fun t _=>(hy t).differentiableAt) (by
    intro t hg he
    have hl:=hg.2.trans_lt hb'
    have hv: (affine (z t)).2=0:=neg_eq_zero.mp he
    have hu: (affine (z t)).1≤0:=le_of_not_gt (fun hk=>hn t hl hk hv)
    have hs:=ht t hl.le
    rw [spin,wedge,hv,zero_mul,sub_zero] at hs
    rw [(hy t).deriv]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hz.height_pos hw t) (neg_of_mul_pos_right hs hu)))
    (show 0≤y a by unfold y;linarith only [ha])
  unfold y at hc;linarith only [hc,hv]
end Chambers.Lag