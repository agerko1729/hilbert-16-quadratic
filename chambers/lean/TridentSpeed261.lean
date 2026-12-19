import TridentReadODE261
import TridentBranch261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident.Edge
open Wheel
open Wheel.Hyperbola (vertical axes)
variable {f:Coeff} {K:Set Plane} {m d e:ℝ}

namespace Boundary
open TridentBranch (Profile velocity Branch)
variable {s:TridentBranch.Profile} {h:Boundary f K s.m} (hs:h.deep) (he:e^2=1)
theorem densityCont:ContinuousOn (fun y=>s.density y*(e*(read hs he y).1)) (Icc 0 h.cap):=by
  have hC:ContinuousOn (fun y=>s.density y*(e*(read hs he y).1)) (Ioc 0 h.cap):=
    s.densityC.continuousOn.mul (continuousOn_const.mul (read_cont hs he).fst)
  intro y hy
  rcases hy.1.eq_or_lt with rfl|hz
  swap
  · exact (hC y ⟨hz,hy.2⟩).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hz)] with t ht hu
      exact ⟨hu,ht.2⟩)
  have hy:s.density 0=0:=Real.zero_rpow s.ap.ne'
  obtain ⟨C,hC⟩:=((h.compact e).image (show Continuous (fun z:Plane=>|e*z.1|) by fun_prop)).bddAbove
  have ht:Tendsto (fun y=>|s.density y| *C) (𝓝[Icc 0 h.cap] 0) (𝓝 0):=by
    simpa only [hy,abs_zero,zero_mul] using (s.densityC.abs.mul_const C).continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto _ _ (𝓝 (s.density 0*_))
  rw [hy,zero_mul]
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_eq_abs,abs_mul]
  rcases ht.1.eq_or_lt with rfl|ht'
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ (read_spec hs he ⟨ht',ht.2⟩).1)) (abs_nonneg _)
def incident (v:∀ z:Plane,(vel f z).1=velocity s z.1 (s.m+z.2)):Branch s h.cap e where
  pos:=h.pos.trans h.cap_above
  sign:=he
  X y:=(read hs he y).1
  cont:=densityCont hs he
  path:=fun _ hy=>signed hs he hy
  stop:=stop hs he
  ode y hy:=by
    have hx:=readD hs he hy
    rw [v,(read_spec hs he (Ioo_subset_Ioc_self hy)).2,show s.m+(y-s.m)=y by ring] at hx
    exact hx
theorem excludes (h:Boundary f K s.m) (hs:h.deep) (v:∀ z:Plane,(vel f z).1=velocity s z.1 (s.m+z.2))
    (hh:∀ z∈rim K,0<z.2 → vel f z≠0):False:=by
  let T:=h.tip (d:=1) (by norm_num)
  have ht:0<T:=h.tip_pos _
  have hw:(0,T)∈rim K:=by simpa using h.tip_mem (d:=1) (by norm_num)
  have hn:0<spin f (0,T):=(h.toGuard.moving hw).resolve_right (hh _ hw ht)
  have hx:(vel f (0,T)).1<0:=by
    unfold spin Affine.wedge at hn
    exact neg_of_mul_neg_right (show T*(vel f (0,T)).1<0 by linarith only [hn]) ht.le
  rw [v,velocity] at hx
  have hm:s.C*T*(s.m+T-s.N)<0:=by linarith only [hx]
  have hu:h.cap<s.N:=sub_neg.mp (neg_of_mul_neg_right hm (mul_pos s.cp ht).le)
  exact TridentBranch.excludes (incident hs (e:= -1) (by norm_num) v)
    (incident hs (e:=1) (by norm_num) v) hu
end Boundary
end Chambers.Trident.Edge